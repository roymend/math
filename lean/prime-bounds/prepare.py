"""Prepare exactly the Lean source closure for this release. Python 3.10+."""

import argparse
from collections import Counter
from contextlib import ExitStack, contextmanager
from hashlib import sha256
from pathlib import Path
import re
import subprocess as sp
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
CACHE = ROOT / ".lake" / "pins"
PINS = {
    # Module prefix, GitHub project, revision, subdirectory, notices.
    "OAI": ("openai/math", "231fff3d84657fd4e36282e32c099d048bbe6b68",
            "lean/", ["lean/LICENSE"]),
    "FixedPointTheorems": (
        "harfe/fixed-point-theorems-lean4", "770940ddf9878cf61952ed53d910b92bca841838",
        "", ["LICENSE"]),
    "Lemmata": ("ZIB-IOL/lemmata", "a2dd430f283febd755a6ee6932d0b0fdabfb330c",
                "lean/", ["lean/Lemmata/FockCircuits/Matrix/Apache-2.0.txt",
                          "lean/Lemmata/FockCircuits/Matrix/NOTICE.md"]),
}
BACKPORT = "https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.35.0/Mathlib/LinearAlgebra/ExteriorAlgebra/BaseChange.lean"
BACKPORT_HASH = "1a7b3f9fd3aa78cb84cbcd5aca1a4f6282f8dfa4bde62ddce2b29eaa61929e02"

# Compatibility with the Lean and Mathlib versions pinned in openai/math.
# No OAI file is changed. No theorem is replaced by an assumption.
EDITS = {
    "Lemmata.FockCircuits.FiniteIdentity": [
        ("Mathlib.Order.Sum.Order", "Mathlib.Data.Sum.Order"),
    ],
    "Lemmata.FockCircuits.MatchingResidue": [
        ("Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange", "Lemmata.BaseChange"),
    ],
    "FixedPointTheorems.cubical_sperner_prep": [
        ("\ndef ccc_fun ", "\nnoncomputable def ccc_fun "),
        ("\ndef coord_change_count ", "\nnoncomputable def coord_change_count "),
        ("rw [Fin.mk.inj_iff]\n    have h3 : SC.n", "rw [Fin.ext_iff]\n    have h3 : SC.n"),
    ],
    "FixedPointTheorems.cubical_sperner": [
        ("theorem strong_cubical_sperner",
         "set_option backward.isDefEq.respectTransparency false in\ntheorem strong_cubical_sperner"),
        ("exact Finset.mem_coe.mpr (Finset.mem_filter.mpr\n"
         "        ⟨Finset.mem_univ I, (hcomp I).mp (h4 ▸ h3)⟩)", "exact (hcomp I).mp (h4 ▸ h3)"),
    ],
}


def compatible(name, data):
    if name not in EDITS:
        return data
    txt = data.decode().replace("\r\n", "\n")
    for old, new in EDITS[name]:
        if txt.count(old) != 1:
            raise ValueError(f"Unexpected source for {name}")
        txt = txt.replace(old, new)
    return ("-- Lean 4.34.1 compatibility changes by PrimeBounds. See prepare.py.\n" + txt).encode()


def exterior_source(file):
    path = file or CACHE / "BaseChange.lean"
    if path.exists():
        data = path.read_bytes()
    elif file is not None:
        raise FileNotFoundError(path)
    else:
        with urlopen(BACKPORT, timeout=120) as stream:
            data = stream.read()
    if sha256(data).hexdigest() != BACKPORT_HASH:
        raise ValueError("Mathlib BaseChange source digest mismatch")
    if file is None:
        install(path, data)
    return data


def install(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"Refusing to overwrite a different dependency at {path}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(data)


@contextmanager
def git_input(prefix, repo):
    slug, commit, _, notices = PINS[prefix]
    path = repo or CACHE / (prefix + ".git")
    if repo is None and not (path / "HEAD").exists():
        sp.run(["git", "init", "--quiet", "--bare", str(path)], check=True)
    git = ["git", "-C", str(path), "--no-replace-objects"]
    if sp.run(git + ["cat-file", "-e", commit + "^{commit}"], stderr=sp.DEVNULL).returncode:
        if repo is not None:
            raise ValueError(f"Missing {commit} in {path}")
        print(f"Fetching {slug} at {commit}", flush=True)
        sp.run(git + ["fetch", "--no-tags", "--depth=1",
                      f"https://github.com/{slug}.git", commit], check=True)

    with sp.Popen(git + ["cat-file", "--batch"], stdin=sp.PIPE, stdout=sp.PIPE) as proc:
        def blob(filename):
            proc.stdin.write(f"{commit}:{filename}\n".encode())
            proc.stdin.flush()
            parts = proc.stdout.readline().split()
            if len(parts) != 3 or parts[1] != b"blob":
                raise ValueError(f"Missing object {filename} at {commit}")
            n = int(parts[2])
            data = proc.stdout.read(n)
            if len(data) != n or proc.stdout.read(1) != b"\n":
                raise IOError(f"Truncated Git response for {filename}")
            return data
        for notice in notices:
            target = notice.removeprefix("lean/") if notice.startswith("lean/Lemmata/") else prefix + "/LICENSE"
            install(ROOT / target, blob(notice))
        yield blob
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError(f"git cat-file failed in {path}")


IMPORT = re.compile(rb"^(?:public\s+)?(?:meta\s+)?import\s+"
                    rb"((?:PrimeBounds|OAI|Lemmata|FixedPointTheorems)(?:\.[a-zA-Z0-9_]+)*)\b", re.M)


def filename(name):
    return name.replace(".", "/") + ".lean"


def closure(args):
    """Return each module's imports and digest after checking all pinned sources."""
    todo = ["PrimeBounds.Checks"] if args.core else ["PrimeBounds.Checks", "Audit"]
    graph, hashes, streams = {}, {}, {}
    with ExitStack() as stack:
        while todo:
            m = todo.pop()
            if m in graph:
                continue
            prefix = m.split(".")[0]
            loc = filename(m)
            if prefix in PINS:
                if m == "Lemmata.BaseChange":
                    data = exterior_source(args.backport)
                else:
                    if prefix not in streams:
                        repo = getattr(args, prefix)
                        streams[prefix] = stack.enter_context(git_input(prefix, repo))
                    data = compatible(m, streams[prefix](PINS[prefix][2] + loc))
                install(ROOT / loc, data)
            else:
                data = (ROOT / loc).read_bytes()
            graph[m] = {d.decode() for d in IMPORT.findall(data)}
            hashes[m] = sha256(data).digest()
            todo.extend(graph[m])
    counts = Counter(m.split(".")[0] for m in graph)
    print("Source closure  " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())), flush=True)
    return graph, hashes


def options():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core", action="store_true", help="Only the component proofs, with the Euclidean input explicit")
    p.add_argument("--backport", type=Path, help="Offline copy of the pinned Mathlib BaseChange source")
    for prefix, (repo, *_) in PINS.items():
        p.add_argument("--" + prefix.lower(), type=Path, dest=prefix, help=f"Existing local Git repository for {repo}")
    return p


if __name__ == "__main__":
    closure(options().parse_args())
