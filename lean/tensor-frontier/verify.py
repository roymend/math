"""Check the TensorFrontier Lean project and its exported axiom reports.

Start in a clean source checkout. By default this checks the main library.
--mathlib-only avoids all three additional upstream repositories.
--plane and --full add the upstream existence proofs. For reruns with the
same Mathlib cache, --no-cache-download avoids fetching binaries again.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

from lowmaps import LAKE, lake_prefix

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
OUT = ROOT / ".lake/build/lib/lean"
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|ofReduceBool|ofReduceNat)\b"
)
REPORT = re.compile(
    r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)


def check_sources():
    files = sorted((ROOT / "TensorFrontier").glob("*.lean")) + sorted(ROOT.glob("*.lean"))
    for f in files:
        for i, line in enumerate(f.read_text(encoding="utf8").splitlines(), 1):
            match = FORBIDDEN.search(line)
            if match:
                raise SystemExit(f"Review {f}:{i} before release ({match[0]}).")
    print(f"Scanned {len(files)} local Lean files.", flush=True)


def assert_audit(source, output):
    requested = re.findall(r"^#print axioms (\S+)", source, re.M)
    if not requested or len(requested) != len(set(requested)):
        raise SystemExit("Empty audit or duplicate declaration.")
    found = {}
    for name, deps in REPORT.findall(output):
        if name in found:
            raise SystemExit(f"Duplicate report for {name}")
        found[name] = {s.strip() for s in deps.split(",") if s.strip()}
    for name in requested:
        if name not in found:
            raise SystemExit(f"Missing report for {name}")
        extra = found[name] - STANDARD
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")
    if set(found) != set(requested):
        raise SystemExit("Unrequested audit output.")
    return len(requested)


def audit(file, lean="lean", save=False, *, prefix=LAKE):
    args = [*prefix, lean]
    if save:
        args.extend(["-o", str(OUT / Path(file).with_suffix(".olean"))])
    result = subprocess.run([*args, file], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf8")
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    count = assert_audit(Path(file).read_text(encoding="utf8"), result.stdout)
    print(f"Checked {count} declarations in {file}.", flush=True)
    return count


def run(*cmd):
    print("+", " ".join(str(x) for x in cmd), flush=True)
    subprocess.run(cmd, check=True)


def mathlib_targets():
    """Return the project roots and directly imported Mathlib cache targets.

    No external source tree is inspected or needed in this mode.
    """
    src = (ROOT / "AuditMathlib.lean").read_text(encoding="utf8")
    main = (ROOT / "Audit.lean").read_text(encoding="utf8")
    checks = set(re.findall(r"^#print axioms (\S+)", src, re.M))
    if not checks or not checks <= set(re.findall(r"^#print axioms (\S+)", main, re.M)):
        raise SystemExit("The Mathlib-only audit must be a subset of the core audit.")
    pattern = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+([^\n]+)", re.M)
    roots = pattern.findall(src)
    if not roots or len(set(roots)) != len(roots):
        raise SystemExit("Missing or duplicate Mathlib-only roots.")
    queue, local, mathlib = list(roots), set(), set()
    while queue:
        mod = queue.pop()
        if re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_]+)+", mod):
            mathlib.add(mod)
        elif re.fullmatch(r"TensorFrontier\.[A-Za-z0-9_]+", mod):
            if mod in local:
                continue
            local.add(mod)
            file = (ROOT / mod.replace(".", "/")).with_suffix(".lean")
            queue.extend(pattern.findall(file.read_text(encoding="utf8")))
        else:
            raise SystemExit(f"Unexpected import in the Mathlib-only scope: {mod}")
    if not mathlib:
        raise SystemExit("Missing Mathlib cache targets.")
    print(f"Selected {len(local)} project modules and {len(mathlib)} direct Mathlib imports.",
          flush=True)
    return roots, sorted(mathlib)


def check_extra(name, lean, *, prefix=LAKE):
    out = OUT / (name + ".olean")
    out.parent.mkdir(exist_ok=True, parents=True)
    run(*prefix, lean, "-o", out, name + ".lean")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repository", type=Path, help="Existing openai/math clone")
    ap.add_argument("--lemmata-repository", type=Path)
    ap.add_argument("--fixed-repository", type=Path)
    ap.add_argument("--no-cache-download", action="store_true")
    scope = ap.add_mutually_exclusive_group()
    scope.add_argument("--mathlib-only", action="store_true",
                       help="Only the modules requiring Lean, Mathlib and its dependencies")
    scope.add_argument("--plane", action="store_true", help="Also check the spectral plane")
    scope.add_argument("--full", action="store_true", help="Also check all upstream existence proofs")
    ap.add_argument("-j", "--jobs", type=int, default=4, help="Concurrency for extra upstream files")
    ap.add_argument("--threads", type=int, default=2, help="Lean threads per extra upstream file")
    ap.add_argument("--fresh-extra", action="store_true", help="Rebuild the entire extra dependency tree")
    ap.add_argument("--extra-lean", type=Path, help="Path to matching Lean built with MMAP=OFF")
    ap.add_argument("--low-maps", action="store_true",
                    help="Use fewer Mathlib IR mappings in the extended Lean builds (Linux)")
    args = ap.parse_args()
    if args.low_maps and not (args.plane or args.full):
        ap.error("Use --low-maps with --plane or --full.")
    lean = str(args.extra_lean.resolve()) if args.extra_lean else "lean"
    if min(args.jobs, args.threads) < 1:
        ap.error("Job and thread counts must be positive")
    prep = [sys.executable, "-B", "prepare.py"]
    for key in ("repository", "lemmata_repository", "fixed_repository"):
        item = getattr(args, key)
        if item:
            prep += ["--" + key.replace("_", "-"), str(item.resolve())]
    os.chdir(ROOT)
    check_sources()
    if args.mathlib_only:
        roots, mathlib = mathlib_targets()
        if not args.no_cache_download:
            run("lake", "exe", "cache", "get", *mathlib)
        run("lake", "build", *roots)
        count = audit("AuditMathlib.lean", save=True)
        print(f"Verification complete. {count} declaration reports passed.", flush=True)
        return
    if args.full:
        prep.append("--full")
    elif args.plane:
        prep.append("--plane")
    run(*prep)
    if not args.no_cache_download:
        run("lake", "exe", "cache", "get")
    run("lake", "build", "TensorFrontier")
    count = audit("Audit.lean")
    with lake_prefix(args.low_maps) as prefix:
        if args.full or args.plane:
            extra = [*prefix, sys.executable, "-B", "build_full.py",
                     "-j", str(args.jobs), "--threads", str(args.threads)]
            if args.extra_lean:
                extra += ["--extra-lean", lean]
            if args.fresh_extra:
                extra.append("--no-cache")
            if not args.full:
                extra.append("OAI.LinearAlgebra.SpectralBooks.EveryField")
            run(*extra)
            check_extra("TensorFrontier/PlaneExistence", lean, prefix=prefix)
            count += audit("AuditPlane.lean", lean, prefix=prefix)
        if args.full:
            check_extra("TensorFrontier/FlatExistence", lean, prefix=prefix)
            check_extra("TensorFrontier/ArithmeticResults", lean, prefix=prefix)
            check_extra("Full", lean, prefix=prefix)
            count += audit("AuditFull.lean", lean, prefix=prefix)
    print(f"Verification complete. {count} declaration reports passed.", flush=True)


if __name__ == "__main__":
    main()
