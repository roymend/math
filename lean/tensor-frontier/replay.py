"""Replay compiled declarations in a fresh Lean kernel environment.

Run after verify.py with matching scope. Without --module the default is
the main library. Use --mathlib-only for the smaller independent scope,
--plane to include the all-field plane, and
--full replays the complete import closure in one fresh environment.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import time

from lowmaps import LAKE, lake_prefix
from verify import OUT, ROOT


def toolchain(override, interpreted):
    stock = subprocess.check_output(["lean", "--version"])
    compiler = str(override.resolve()) if override else "lean"
    if subprocess.check_output([compiler, "--version"]) != stock:
        raise SystemExit("Mismatched Lean version.")
    if interpreted:
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        return [compiler, "--run", str(prefix / "src/lean/LeanChecker.lean")]
    if override:
        checker = override.resolve().with_name("leanchecker")
        if not checker.is_file():
            raise SystemExit("Expected leanchecker next to the selected lean. Try --interpreted.")
        return [str(checker)]
    return ["leanchecker"]


def replay(command, module, *, prefix=LAKE, focused=None):
    if not re.fullmatch(r"(?:AuditMathlib|Full|TensorFrontier(?:\.[A-Za-z0-9_]+)*)", module):
        raise SystemExit(f"Expected a project module, got {module}")
    artifact = (OUT / module.replace(".", "/")).with_suffix(".olean")
    if not artifact.is_file():
        raise SystemExit(f"Missing {artifact}. Run verify.py for the same scope first.")
    start = time.monotonic()
    flags = ["--fresh", "--verbose", module] if focused is None else [module, *focused]
    args = [*prefix, *command, *flags]
    print("+", " ".join(args), flush=True)
    p = subprocess.run(args, capture_output=True, encoding="utf8", errors="replace")
    print(p.stdout, end="", flush=True)
    if p.stderr:
        print(p.stderr, end="", file=sys.stderr, flush=True)
    p.check_returncode()
    if focused is None:
        if f"replaying {module} with --fresh" not in p.stdout.splitlines():
            raise SystemExit(f"Checker did not confirm fresh replay of {module}.")
    elif not re.search(r"^Passed fresh replay of [1-9]\d* roots and their dependencies\.$",
                       p.stdout, re.M):
        raise SystemExit("Focused checker did not confirm the result.")
    print(f"Fresh replay of {module} passed in {time.monotonic() - start:.1f}s.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--mathlib-only", action="store_true")
    group.add_argument("--plane", action="store_true")
    group.add_argument("--full", action="store_true")
    group.add_argument("--module", help="Only replay this specific local module")
    parser.add_argument("--extra-lean", type=Path, help="Lean with matching leanchecker, e.g. MMAP=OFF")
    parser.add_argument("--interpreted", action="store_true",
                        help="Run the toolchain LeanChecker.lean with lean --run")
    parser.add_argument("--low-maps", action="store_true",
                        help="Load Mathlib proof files without optional compiler IR (Linux)")
    parser.add_argument("--focused", nargs="*", metavar="NAME",
                        help="Replay all local logical declarations or just the given Lean names, "
                             "with their complete logical dependencies")
    args = parser.parse_args()
    path = args.extra_lean.resolve() if args.extra_lean else None
    os.chdir(ROOT)
    if args.focused is not None:
        if args.interpreted:
            parser.error("--interpreted selects LeanChecker.lean and cannot be used with --focused.")
        if args.plane and args.focused:
            parser.error("For a particular plane result use --module TensorFrontier.PlaneExistence.")
        checker = [str(path) if path else "lean", "--run", "tools/CheckProof.lean"]
        if path and subprocess.check_output([str(path), "--version"]) != subprocess.check_output(
                ["lean", "--version"]):
            raise SystemExit("Mismatched Lean version.")
    else:
        checker = toolchain(path, args.interpreted)
    if args.mathlib_only:
        modules = ["AuditMathlib"]
    elif args.module or args.full:
        modules = [args.module or "Full"]
    else:
        modules = ["TensorFrontier"]
        if args.plane:
            modules.append("TensorFrontier.PlaneExistence")
    with lake_prefix(args.low_maps, proof_only=True) as prefix:
        for module in modules:
            replay(checker, module, prefix=prefix, focused=args.focused)


if __name__ == "__main__":
    main()
