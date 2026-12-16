"""Prepare the pinned public dependency and check the proofs and the axiom list."""
from __future__ import annotations

import argparse
import io
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
REV = "231fff3d84657fd4e36282e32c099d048bbe6b68"
REMOTE = "https://github.com/openai/math.git"
TREE = "lean/OAI/LinearAlgebra"


def git(repo: Path, *args: str, capture: bool = False):
    return subprocess.run(
        ["git", "-c", "core.autocrlf=false", "-C", str(repo), *args],
        check=True, stdout=subprocess.PIPE if capture else None,
    ).stdout


def prepare(repo: Path | None) -> None:
    with tempfile.TemporaryDirectory() as scratch:
        if repo is None:
            repo = Path(scratch)
            git(repo, "init", "--quiet")
            git(repo, "remote", "add", "origin", REMOTE)
            git(repo, "config", "remote.origin.promisor", "true")
            git(repo, "config", "remote.origin.partialclonefilter", "blob:none")
            git(repo, "fetch", "--filter=blob:none", "--depth=1", "origin", REV)
            # Ask for this tree in one batch before reading the Git objects.
            git(repo, "checkout", REV, "--", TREE, "lean/LICENSE")
        data = git(repo, "archive", "--format=tar", REV, TREE, "lean/LICENSE", capture=True)
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            def read(path: str) -> bytes:
                return archive.extractfile("lean/" + path).read()

            def imports(source: str) -> list[str]:
                return re.findall(r"^(?:public )?import (OAI\.[\w.]+)", source, re.M)

            pending = []
            for src in (ROOT / "SingleSolve").glob("*.lean"):
                pending.extend(imports(src.read_text(encoding="utf-8")))
            files = {"OAI/LICENSE": read("LICENSE")}
            while pending:
                path = pending.pop().replace(".", "/") + ".lean"
                if path in files:
                    continue
                files[path] = read(path)
                pending.extend(imports(files[path].decode("utf-8")))
            for path, content in files.items():
                out = ROOT / path
                if out.exists():
                    if out.read_bytes() != content:
                        raise SystemExit(f"Local dependency differs from {REV}: {path}")
                    continue
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_bytes(content)
            print(f"Verified {len(files)-1} OpenAI modules at {REV}.", flush=True)


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--repository", type=Path, help="existing openai/math Git repository containing the pinned commit")
    cli.add_argument("--prepare-only", action="store_true", help="only extract the required source files")
    cli.add_argument("--no-cache", action="store_true", help="skip mathlib's binary cache download")
    args = cli.parse_args()
    prepare(args.repository)
    if args.prepare_only:
        return
    if not args.no_cache:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "SingleSolve"], cwd=ROOT, check=True)
    result = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT,
                            stdout=subprocess.PIPE, encoding="utf-8", check=True)
    print(result.stdout, end="")
    names = re.findall(r"^#print axioms (\S+)", (ROOT / "Audit.lean").read_text(encoding="utf-8"), re.M)
    for name in names:
        line = re.search(re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^\]]*)\]", result.stdout)
        if not line or set(re.split(r",\s*", line[1])) != {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axiom report for {name}.")
    print(f"All {len(names)} axiom checks passed.")


if __name__ == "__main__":
    main()
