"""Compile the proof graph and check every requested axiom report on Linux."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
from graphlib import TopologicalSorter
from hashlib import sha256
import heapq
import json
import os
from pathlib import Path
import re
import subprocess as sp
from tempfile import NamedTemporaryFile
import time

import prepare


OUTPUT = Path(".lake/build/lib/lean")
RECORD = Path(".lake/verification")
VERSION = b"5045d0056413266e57c625dcd7c365b10e377c52"
AUDITS = {"PrimeBounds.Checks", "Audit"}
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def check_reports(name, text):
    expected = re.findall(r"^#print axioms (\S+)", Path(prepare.filename(name)).read_text(), re.M)
    actual = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    if not expected or [t for t, _ in actual] != expected:
        raise RuntimeError(f"Incomplete axiom reports in {name}\n{text[-2000:]}")
    for t, axioms in actual:
        extra = set(re.split(r",\s*", axioms.strip())) - PERMITTED
        if extra:
            raise RuntimeError(f"Unexpected axioms for {t}: {extra}")
    print(f"{name} passed {len(expected)} axiom checks. Reports in {RECORD / (name + '.log')}",
          flush=True)


def large_imports(graph):
    """Select modules with at least 7,000 transitive project modules, including themselves."""
    closure = {}
    for i, name in enumerate(TopologicalSorter(graph).static_order()):
        mask = 1 << i
        for dep in graph[name]:
            mask |= closure[dep]
        closure[name] = mask
    return {m for m, mask in closure.items() if mask.bit_count() >= 7000}


def low_map_artifacts():
    """Limit compiler IR only. Retain all three declaration files of each selected module."""
    package = Path(".lake/packages/mathlib")
    lib = package / ".lake/build/lib/lean"
    arts = {}
    for ir in sorted((lib / "Mathlib").rglob("*.ir")):
        stem = ir.relative_to(lib).with_suffix("")
        if {"Tactic", "Lean", "Util", "Testing", "Init"}.intersection(stem.parts):
            continue
        if ir.stat().st_size > 64000:
            continue
        src = (package / stem.with_suffix(".lean")).read_bytes()
        if re.search(rb"\b(?:builtin_initialize|initialize|elab|elab_rules|macro|macro_rules|syntax|simproc)\b", src):
            continue
        decls = [ir.with_suffix(e) for e in (".olean", ".olean.server", ".olean.private")]
        if not all(p.is_file() for p in decls):
            raise RuntimeError(f"Incomplete Mathlib declarations for {stem}")
        arts[".".join(stem.parts)] = [[str(p.resolve()) for p in decls], []]
    if not arts:
        raise RuntimeError("No Mathlib build found for --low-maps. Install the Mathlib cache first.")
    print(f"Large imports will skip compiler IR for {len(arts)} Mathlib modules.", flush=True)
    return arts


@contextmanager
def setup_file(name, artifacts):
    """Use Lean's --setup interface. Keep the source header and all proof terms."""
    if not artifacts:
        yield []
        return
    setup = {"name": name, "package": None, "isModule": False, "imports": None,
             "importArts": artifacts, "dynlibs": [], "plugins": [], "options": {}}
    with NamedTemporaryFile(mode="w", suffix=".setup.json", dir=RECORD) as f:
        json.dump(setup, f, separators=(",", ":"))
        f.flush()
        yield ["--setup", f.name]


def build(graph, hashes, args, compiler, version):
    OUTPUT.mkdir(parents=True, exist_ok=True)
    RECORD.mkdir(parents=True, exist_ok=True)
    base = sha256(version + Path("lake-manifest.json").read_bytes()).digest()
    large = large_imports(graph) if args.low_maps else set()
    import_arts = low_map_artifacts() if large else None
    completed = {}
    order = TopologicalSorter(graph)
    order.prepare()
    pending = []
    jobs = {}
    start = time.monotonic()
    hits = 0

    def compile_one(m):
        src = Path(prepare.filename(m))
        out = OUTPUT / src.with_suffix(".olean")
        stamp = RECORD / (m + ".sha")
        own = m.startswith("PrimeBounds") or m == "Audit"
        flags = ["-DautoImplicit=false"] if m.startswith("OAI.") else []
        if own:
            flags += ["-DwarningAsError=true", "-Dwarn.sorry=true"]
        digest = sha256(base + hashes[m] + repr(flags).encode())
        if m in large:
            digest.update(b"--low-maps")
        for n in sorted(graph[m]):
            digest.update(completed[n])
        key = digest.digest()
        data = src.read_bytes()
        if sha256(data).digest() != hashes[m]:
            raise RuntimeError(f"Source changed during the build: {src}. Please restart verification.")
        artifacts = [out]
        if re.search(rb"^module\s*$", data, re.M):
            artifacts += [out.with_suffix(k) for k in (".olean.server", ".olean.private", ".ir", ".ir.sig")]
        if not args.fresh and m not in AUDITS and stamp.is_file():
            if stamp.read_bytes() == key and all(f.is_file() for f in artifacts):
                return key, True
        if own:
            data = data.decode("utf-8")
            if re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*(?:private\s+)?axiom\b",
                         data, re.M):
                raise RuntimeError(f"Unexpected proof shortcut in {m}")
        out.parent.mkdir(exist_ok=True, parents=True)
        stamp.unlink(missing_ok=True)
        log = RECORD / (m + ".log")
        cmd = [compiler, "-j", str(args.threads), *flags, "-o", str(out), str(src)]
        with setup_file(m, import_arts if m in large else None) as setup, log.open("wb") as f:
            ret = sp.run(cmd + setup, stdout=f, stderr=sp.STDOUT)
        text = log.read_text(errors="replace")
        if ret.returncode or "declaration uses 'sorry'" in text:
            raise RuntimeError(f"Lean failed in {m} (status {ret.returncode}). See {log}\n{text[-2500:]}")
        if not all(f.is_file() for f in artifacts):
            raise RuntimeError(f"Incomplete Lean output for {m}")
        if m in AUDITS:
            check_reports(m, text)
        if not text:
            log.unlink()
        stamp.write_bytes(key)
        return key, False

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while order.is_active():
            for m in order.get_ready():
                heapq.heappush(pending, m)
            while len(jobs) < args.jobs and pending:
                m = heapq.heappop(pending)
                jobs[pool.submit(compile_one, m)] = m
            done, _ = wait(jobs, return_when=FIRST_COMPLETED)
            for job in done:
                m = jobs.pop(job)
                completed[m], hit = job.result()
                hits += int(hit)
                order.done(m)
                n = len(completed)
                if n % 100 == 0 or m in AUDITS or n == len(graph):
                    print(f"{n}/{len(graph)} ({hits} cached) {time.monotonic()-start:.0f}s  {m}",
                          flush=True)
    if len(completed) != len(graph):
        raise RuntimeError("Incomplete build")


def main():
    p = prepare.options()
    p.description = __doc__
    p.add_argument("--jobs", type=int, default=1, help="Concurrent Lean processes")
    p.add_argument("--threads", type=int, default=2, help="Threads per process")
    p.add_argument("--lean", type=Path, help="Matching Lean executable built without mmap")
    p.add_argument("--low-maps", action="store_true",
                   help="Reduce memory mappings for large imports using Lean's --setup option")
    p.add_argument("--replay", action="store_true",
                   help="Replay the audited declarations from an empty environment with stock Lean")
    p.add_argument("--fresh", action="store_true", help="Recompile even if a local build stamp matches")
    p.add_argument("--no-download", action="store_true", help="Skip lake exe cache get for a provisioned Mathlib")
    args = p.parse_args()
    if min(args.threads, args.jobs) <= 0:
        p.error("The numbers of jobs and threads must be positive.")
    graph, hashes = prepare.closure(args)
    compiler = str(args.lean.resolve()) if args.lean else "lean"
    os.chdir(prepare.ROOT)
    os.environ.pop("LEAN_PATH", None)
    version = sp.check_output(["lean", "--version"])
    if VERSION not in version or sp.check_output([compiler, "--version"]) != version:
        raise RuntimeError("Use the Lean revision in lean-toolchain.")
    print(version.decode().strip(), flush=True)
    if not args.no_download:
        sp.run(["lake", "exe", "cache", "get"], check=True)
    paths = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    os.environ["LEAN_PATH"] = str(OUTPUT.resolve()) + os.pathsep + paths
    build(graph, hashes, args, compiler, version)
    if args.replay:
        audits = ["PrimeBounds.Checks"] if args.core else ["PrimeBounds.Checks", "Audit"]
        sp.run(["lean", "-j", "1", "-s", "262144", "-DwarningAsError=true",
                "-Dwarn.sorry=true", "--run", "Replay.lean", *audits], check=True)
    if args.core:
        print("Core verification complete. The Euclidean existence theorem is an explicit input.")
    else:
        print("Full verification complete, including the Euclidean existence theorem.")


if __name__ == "__main__":
    main()
