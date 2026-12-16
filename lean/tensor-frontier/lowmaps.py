"""Optional Linux search path with fewer simultaneous file mappings.

Lean loads the same proof data from the same files. The temporary
Mathlib directory omits optional compiler intermediate representations,
except for libraries needed for elaboration. See docs/BUILD.md.
"""
from __future__ import annotations

from contextlib import contextmanager
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
LAKE = ("lake", "env")
PROOF = (".olean", ".olean.server", ".olean.private")
IR = (".ir", ".ir.sig")
# This choice is specific to the pinned Mathlib. In particular, elaborating
# a file can execute initializers even if the file uses no tactics.
RUNTIME = {"Tactic", "Lean", "Util", "Data", "Control", "Basic", "Logic",
           "Order", "Init", "Testing", "Deprecated", "Notation"}
META = re.compile(rb"^(?:(?:public|private|scoped|local|noncomputable|protected|unsafe)\s+)*"
                  rb"(?:initialize|builtin_initialize|elab|meta|macro|syntax|"
                  rb"@\[(?:builtin|.*_elab))\b", re.M)


def need_runtime(source: Path, rel: Path) -> bool:
    if len(rel.parts) < 2 or rel.parts[1] in RUNTIME:
        return True
    # A generated specialization of Function.update in this module is used by
    # OAI.ThreeFlat.Diagonal.NavigationRootPublication at code generation time.
    if rel.as_posix() == "Mathlib/Analysis/Calculus/ContDiff/FaaDiBruno.olean":
        return True
    src = (source / rel).with_suffix(".lean")
    return src.is_file() and META.search(src.read_bytes()) is not None


def link_mathlib(source: Path, dest: Path, proof_only: bool):
    """Populate an empty directory. Never modify the cached Mathlib files."""
    lib = source / ".lake/build/lib/lean"
    if not (lib / "Mathlib").is_dir():
        raise SystemExit("Build or fetch Mathlib before using --low-maps.")
    linked = ir = 0
    for folder in [lib, *(Path(d) for d, _, _ in os.walk(lib / "Mathlib"))]:
        out = dest / folder.relative_to(lib)
        out.mkdir(exist_ok=True)
        for file in folder.glob("*.olean"):
            if folder == lib and file.stem != "Mathlib":
                continue
            parts = PROOF
            if not proof_only and need_runtime(source, file.relative_to(lib)):
                parts += IR
            for ext in parts:
                origin = file.with_suffix(ext)
                if not origin.is_file():
                    continue
                target = out / origin.name
                target.symlink_to(origin)
                if not target.samefile(origin):
                    raise SystemExit(f"Mismatched link for {origin}")
                linked += int(ext in PROOF)
                ir += int(ext == ".ir")
    if not linked:
        raise SystemExit("No compiled Mathlib modules found.")
    return linked, ir


@contextmanager
def lake_prefix(enabled=False, *, proof_only=False):
    """Return the prefix for an argument vector to run in the Lake environment."""
    if not enabled:
        yield LAKE
        return
    if not sys.platform.startswith("linux"):
        raise SystemExit("--low-maps requires Linux or WSL with symlink support.")
    source = (ROOT / ".lake/packages/mathlib").resolve()
    normal = subprocess.check_output([*LAKE, "printenv", "LEAN_PATH"],
                                     cwd=ROOT, text=True).rstrip("\n")
    library = source / ".lake/build/lib/lean"
    if not any(Path(p).resolve() == library for p in normal.split(os.pathsep) if p):
        raise SystemExit("The project's Mathlib is missing from Lake's LEAN_PATH.")
    with TemporaryDirectory(dir=ROOT / ".lake", prefix="mathlib-path-") as folder:
        if os.pathsep in folder:
            raise SystemExit("Invalid search path component for --low-maps.")
        linked, ir = link_mathlib(source, Path(folder), proof_only)
        print(f"Using the same {linked} Mathlib proof files with {ir} compiler IR files.",
              flush=True)
        yield (*LAKE, "env", f"LEAN_PATH={folder}{os.pathsep}{normal}",
               f"TENSORFRONTIER_FULL_IR={normal}")
