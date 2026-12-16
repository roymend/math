"""Memory-conscious Lean build of the optional upstream flat-existence proof.

Run from this project via 'lake env python3 build_full.py'. Produces Lean
objects only. No C compilation, source rewriting or weakening of checks.
Every file is passed directly to the pinned Lean checker. To build the core,
use 'lake build' first. See README.md.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from collections import defaultdict
import heapq

ROOT = Path(__file__).resolve().parent
IMPORT = re.compile(rb"^(?:public\s+)?(?:meta\s+)?import\s+((?:OAI|Lemmata|FixedPointTheorems)(?:\.[A-Za-z0-9_]+)+)", re.M)
OUT = Path(".lake/build/lib/lean")
LOG = Path(".lake/full-logs")
BASE = ("OAI.Hierarchy.PrimeFlats", "OAI.Hierarchy.Homogenization",
        "OAI.Hierarchy.FlatFieldTransfer")


def dependencies(src):
    return set(s.decode() for s in IMPORT.findall(src))


def path(module):
    return Path(*module.split("."))


def check_file(cmd, out):
    """Retry an elaboration error with the ordinary Lake path in --low-maps mode."""
    code = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT).returncode
    normal = os.environ.get("TENSORFRONTIER_FULL_IR")
    if code == 1 and normal and os.environ.get("LEAN_PATH", "").endswith(os.pathsep + normal):
        out.write(b"\nRetrying with all Mathlib compiler IR files.\n")
        out.flush()
        env = dict(os.environ, LEAN_PATH=normal)
        code = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, env=env).returncode
    return code


def main():
    os.chdir(ROOT)
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("-j", "--jobs", type=int, default=4)
    a.add_argument("--threads", type=int, default=2)
    a.add_argument("--no-cache", action="store_true")
    a.add_argument("--extra-lean", type=Path, help="Optional matching Lean built with MMAP=OFF")
    a.add_argument("--keep-going", action="store_true")
    a.add_argument("targets", nargs="*")
    args = a.parse_args()
    if min(args.jobs, args.threads) < 1:
        a.error("Expected positive concurrency")
    t0 = time.monotonic()
    version = subprocess.check_output(["lean", "--version"])
    lean = str(args.extra_lean.resolve()) if args.extra_lean else "lean"
    if args.extra_lean and subprocess.check_output([lean, "--version"]) != version:
        a.error("The alternate checker must match the pinned Lean toolchain.")
    LOG.mkdir(parents=True, exist_ok=True)
    todo = list(args.targets or BASE)
    deps, hashes, split_modules = {}, {}, set()
    parents = defaultdict(set)
    while todo:
        m = todo.pop()
        if m in deps:
            continue
        if not re.fullmatch(r"(?:OAI|Lemmata|FixedPointTheorems)(?:\.[A-Za-z0-9_]+)+", m):
            a.error(f"Invalid module {m}")
        data = path(m).with_suffix(".lean").read_bytes()
        if re.search(rb'^module\s*$', data, re.M):
            split_modules.add(m)
        hashes[m] = hashlib.sha256(data + version)
        deps[m] = dependencies(data)
        todo.extend(deps[m])
        for d in deps[m]:
            parents[d].add(m)
    remaining = {m: len(ds) for m, ds in deps.items()}
    ready = []
    for m, n in remaining.items():
        if n == 0:
            heapq.heappush(ready, (-len(parents[m]), m))
    keys = {}
    count = cached = 0
    failures = []
    print(f"{len(deps)} modules. {args.jobs} parallel jobs and {args.threads} threads each.", flush=True)

    def build(m):
        file = path(m)
        obj = (OUT / file).with_suffix(".olean")
        log = LOG / (m + ".log")
        tag = LOG / (m + ".key")
        h = hashes[m]
        for d in sorted(deps[m]):
            h.update(keys[d].encode())
        key = h.hexdigest()
        artifacts = [obj]
        if m in split_modules:
            artifacts += [obj.with_suffix(ext) for ext in (".olean.server", ".olean.private", ".ir", ".ir.sig")]
        if not args.no_cache and all(x.is_file() for x in artifacts):
            if tag.exists() and tag.read_text() == key:
                return (0, key, True, "")
            # Core objects have already been built by Lake from the same pin.
            if not tag.exists() and obj.with_suffix(".trace").exists():
                return (0, key, True, "")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, "-j", str(args.threads), "-o", str(obj)]
        if m.startswith("OAI."):
            cmd.append("-DautoImplicit=false")
        cmd.append(str(file.with_suffix(".lean")))
        tag.unlink(missing_ok=True)
        with log.open("wb") as out:
            code = check_file(cmd, out)
        if code:
            return (code, "", False, log.read_text(errors="replace")[-1600:])
        tag.write_text(key)
        if log.stat().st_size == 0:
            log.unlink()
        return (0, key, False, "")

    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = {}
        while ready or running:
            while ready and len(running) < args.jobs and (not failures or args.keep_going):
                _, m = heapq.heappop(ready)
                running[pool.submit(build, m)] = m
            if not running:
                break
            done, _ = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for job in done:
                m = running.pop(job)
                code, key, hit, diagnostic = job.result()
                if code:
                    failures.append(m)
                    print(f"ERROR {code} {m}\n{diagnostic}", flush=True)
                    continue
                cached += int(hit)
                keys[m] = key
                count += 1
                for n in parents[m]:
                    remaining[n] -= 1
                    if not remaining[n]:
                        heapq.heappush(ready, (-len(parents[n]), n))
                if count % 100 == 0 or count == len(deps) or (not hit and count < 30):
                    print(f"{count}/{len(deps)} ({cached} cached) {time.monotonic()-t0:.1f}s {m}", flush=True)
    if failures or count != len(deps):
        sys.exit(f"{count}/{len(deps)} built. Errors in " + ", ".join(failures))
    print("Completed.", flush=True)


if __name__ == "__main__":
    main()
