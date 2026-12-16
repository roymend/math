"""Extract the pinned Lean dependencies and verify all existing source bytes.

Run prepare.py for the main library. Add --plane for the all-field spectral
plane or --full for both existence proofs. The three --*-repository options
let already available Git checkouts supply objects without network access.
"""
from __future__ import annotations

import argparse
import contextlib
from collections import Counter
from pathlib import Path
import re
import subprocess

import compat

ROOT = Path(__file__).resolve().parent
SOURCES = {
    "OAI": ("https://github.com/openai/math.git",
            "231fff3d84657fd4e36282e32c099d048bbe6b68", "lean/"),
    "Lemmata": ("https://github.com/ZIB-IOL/lemmata.git",
                "a2dd430f283febd755a6ee6932d0b0fdabfb330c", "lean/"),
    "FixedPointTheorems": ("https://github.com/harfe/fixed-point-theorems-lean4.git",
                           "770940ddf9878cf61952ed53d910b92bca841838", ""),
}
NOTICES = {
    "OAI": {"lean/LICENSE": "OAI/LICENSE"},
    "Lemmata": {
        "docs/tensor-rank/LICENSE.txt": "Lemmata/TensorRank/LICENSE.txt",
        "docs/tensor-rank/NOTICE.txt": "Lemmata/TensorRank/NOTICE.txt",
    },
    "FixedPointTheorems": {"LICENSE": "FixedPointTheorems/LICENSE"},
}
IMPORT = re.compile(
    rb"^(?:public\s+)?(?:meta\s+)?import\s+"
    rb"((?:TensorFrontier|OAI|Lemmata|FixedPointTheorems)(?:\.[A-Za-z0-9_]+)*)\b",
    re.M,
)


def dependencies(data):
    return [s.decode().replace(".", "/") + ".lean" for s in IMPORT.findall(data)]


def install(file, data):
    out = ROOT / file
    if out.exists():
        if out.read_bytes() != data:
            raise SystemExit(f"Existing source differs from pinned source: {out}")
    else:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)


@contextlib.contextmanager
def source(key, existing):
    url, commit, _ = SOURCES[key]
    if existing is None:
        repo = ROOT / ".lake" / "upstream" / key
        repo.mkdir(parents=True, exist_ok=True)
        cmd = ["git", "-C", str(repo)]
        if not (repo / "HEAD").exists():
            subprocess.run(cmd + ["init", "--bare", "-q"], check=True)
        if subprocess.run(cmd + ["cat-file", "-e", commit + "^{commit}"],
                          stderr=subprocess.DEVNULL).returncode:
            print(f"Fetching {key} at {commit}...", flush=True)
            subprocess.run(cmd + ["fetch", "--depth=1", url, commit], check=True)
    else:
        cmd = ["git", "-C", str(existing)]
    with subprocess.Popen(cmd + ["cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        def read(file):
            proc.stdin.write(f"{commit}:{file}\n".encode())
            proc.stdin.flush()
            result = proc.stdout.readline().split()
            if len(result) != 3 or result[1] != b"blob":
                raise SystemExit(f"Missing {file} in {key} at {commit}")
            data = proc.stdout.read(int(result[2]))
            if proc.stdout.read(1) != b"\n":
                raise SystemExit(f"Invalid git response for {file}")
            return data

        yield read
        proc.stdin.close()
        if proc.wait():
            raise SystemExit(f"Git cat-file failed for {key}")


def prepare(args):
    queue = ["Full.lean" if args.full else "TensorFrontier.lean"]
    if args.plane:
        queue.append("TensorFrontier/PlaneExistence.lean")
    repos = {"OAI": args.repository, "Lemmata": args.lemmata_repository,
             "FixedPointTheorems": args.fixed_repository}
    counts = Counter()
    seen = set()
    with contextlib.ExitStack() as ctx:
        readers = {}
        while queue:
            file = queue.pop()
            if file in seen:
                continue
            seen.add(file)
            key = file.split("/")[0].removesuffix(".lean")
            counts[key] += 1
            if key in {"TensorFrontier", "Full"}:
                data = (ROOT / file).read_bytes()
            elif file == "Lemmata/BaseChange.lean":
                data = compat.backport(ROOT)
                install(file, data)
            else:
                if key not in readers:
                    readers[key] = ctx.enter_context(source(key, repos[key]))
                    for src, out in NOTICES[key].items():
                        install(out, readers[key](src))
                raw = readers[key](SOURCES[key][2] + file)
                data = compat.adapt(file, raw)
                install(file, data)
            queue.extend(dependencies(data))
        if any(file.startswith("Lemmata/FockCircuits/") for file in seen):
            for name in ["NOTICE.md", "Apache-2.0.txt"]:
                out = "Lemmata/FockCircuits/Matrix/" + name
                install(out, readers["Lemmata"]("lean/" + out))
        for key, number in sorted(counts.items()):
            print(f"Verified {number} modules in {key}" +
                  (f" at {SOURCES[key][1]}." if key in SOURCES else "."))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, help="Existing openai/math clone")
    parser.add_argument("--lemmata-repository", type=Path, help="Existing ZIB-IOL/lemmata clone")
    parser.add_argument("--fixed-repository", type=Path, help="Existing harfe fixed-point clone")
    parser.add_argument("--plane", action="store_true")
    parser.add_argument("--full", action="store_true")
    prepare(parser.parse_args())
