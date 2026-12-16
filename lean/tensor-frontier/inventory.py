"""Build linked statement and dependency indexes from compiled Lean declarations.

Use after verify.py with the same build scope. By default the result goes in
.lake/index. Run with --full --write to regenerate the distributed Markdown.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from collections import defaultdict

from prepare import ROOT, SOURCES, dependencies as source_imports
from lowmaps import LAKE, lake_prefix
from verify import STANDARD

LIB = "TensorFrontier."
BUILDS = [
    ("Core", "Audit.lean"),
    ("Plane", "AuditPlane.lean"),
    ("Full", "AuditFull.lean"),
]


def read_audits(level):
    selected = [("Mathlib only", "AuditMathlib.lean")] if level < 0 else BUILDS[:level + 1]
    names = {}
    imports = []
    for scope, file in selected:
        s = (ROOT / file).read_text(encoding="utf8")
        imports.extend(re.findall(r"^import .+$", s, flags=re.M))
        for decl in re.findall(r"^#print axioms (\S+)", s, flags=re.M):
            if decl in names or not re.fullmatch(r"TensorFrontier\.[A-Za-z0-9_.'₀-₉]+", decl):
                raise ValueError(f"Duplicate or invalid name {decl}")
            names[decl] = scope
    if level >= 0:
        basic, _ = read_audits(-1)
        if any(names.get(n) != "Core" for n in basic):
            raise ValueError("Mathlib-only entries must be in the core audit")
        for n in basic:
            names[n] = "Mathlib only"
    return names, imports


def local_modules(imports):
    """Transitive source closure of the selected project imports."""
    expected = set()
    todo = [s.removeprefix("import ").strip() for s in imports]
    while todo:
        mod = todo.pop()
        if mod in expected:
            continue
        expected.add(mod)
        src = (ROOT / source_file(mod)).read_bytes()
        for file in source_imports(src):
            if file == "TensorFrontier.lean" or file.startswith("TensorFrontier/"):
                todo.append(file.removesuffix(".lean").replace("/", "."))
    return expected


def collect(lean, names, imports, *, prefix=LAKE):
    template = (ROOT / "tools/Inventory.lean").read_text(encoding="utf8")
    src = template.replace("-- The generator inserts library imports here.", "\n".join(imports))
    src += "\nset_option maxHeartbeats 0 in\n#eval inventory [\n"
    src += ",\n".join("  `" + name for name in names) + "]\n"
    path = ROOT / ".lake/BuildInventory.lean"
    path.write_text(src, encoding="utf8")
    local, external = {}, {}
    count, axioms = None, set()
    modules = set()
    with subprocess.Popen([*prefix, lean, str(path)], cwd=ROOT, stdout=subprocess.PIPE,
                          encoding="utf8") as proc:
        for line in proc.stdout:
            if line.startswith("@AXS "):
                if count is not None:
                    raise ValueError("Duplicate local axiom count")
                count, deps = json.loads(line[5:])
                axioms = set(deps)
            elif line.startswith("@MOD "):
                mod = line[5:].strip()
                if mod in modules:
                    raise ValueError(f"Duplicate module report {mod}")
                modules.add(mod)
            elif line.startswith("@EXT "):
                name, mod, lineno = json.loads(line[5:])
                external[name] = (mod, lineno)
            elif line.startswith("@LOC "):
                (name, mod, lineno), deps, stmt, is_thm = json.loads(line[5:])
                if name in local:
                    raise ValueError(f"Duplicate {name}")
                local[name] = (mod, lineno, deps, stmt, is_thm)
            else:
                print(line, end="", file=sys.stderr)
        if proc.wait():
            raise SystemExit("Failed to import and inspect Lean modules.")
    difference = local_modules(imports) ^ modules
    if difference:
        raise ValueError(f"Imported modules differ from source closure: {sorted(difference)}")
    print(f"Matched the compiled and source imports of {len(modules)} project modules.")
    if not count or count != len(local) or not axioms <= STANDARD:
        raise ValueError(f"Local axiom scan incomplete or failed ({count}, {sorted(axioms)})")
    print(f"Scanned {count} local declarations. Axioms {sorted(axioms)}")
    for name in names:
        mod, lineno, _, stmt, is_thm = local[name]
        if not (stmt and lineno):
            raise ValueError(f"Missing declaration information for {name}")
        if lineno > len((ROOT / source_file(mod)).read_text(encoding="utf8").splitlines()):
            raise ValueError(f"Stale source line for {name}")
    return local, external


def dependencies(name, local, external):
    visited, inputs = set(), set()
    pending = [name]
    while pending:
        here = pending.pop()
        if here in visited:
            continue
        visited.add(here)
        if here in external:
            inputs.add(here)
        elif here in local:
            pending.extend(local[here][2])
        else:
            raise ValueError(f"Missing reachable name {here} in proof of {name}")
    return inputs, visited.difference(inputs)


def source_file(module):
    return module.replace(".", "/") + ".lean"


def line_link(mod, line, upstream=False):
    path = source_file(mod)
    if upstream:
        url, commit, folder = SOURCES[mod.split(".")[0]]
        base = f"{url.removesuffix('.git')}/blob/{commit}/{folder}"
        if mod == "Lemmata.BaseChange":
            base = "https://github.com/leanprover-community/mathlib4/blob/v4.35.0/"
            path = "Mathlib/LinearAlgebra/ExteriorAlgebra/BaseChange.lean"
    else:
        base = "../"
    return base + path + (f"#L{line}" if line else "")


def short(name):
    return name.removeprefix(LIB)


def render(names, local, external):
    closures = {n: dependencies(n, local, external) for n in names}
    refs = set().union(*(a for a, _ in closures.values()))
    ids = {n: f"E{i:03d}" for i, n in enumerate(sorted(refs), 1)}
    group = defaultdict(list)
    for n in sorted(names):
        group[short(n).split(".")[0]].append(n)
    guide = ["# Theorem statements", "",
             f"Lean printed the following {len(names)} types from the compiled library. "
             "Each name omits the common `TensorFrontier.` prefix. The source link "
             "opens the declaration. The build column gives the smallest verification "
             "command that includes its audit. See [the build instructions](../README.md) "
             "and [the list of external theorems](DEPENDENCIES.md).", "",
             "The dependency line follows paths through local declarations only. "
             "The counts include generated declarations. They do not count lines of proof. "
             "Types use Lean's usual pretty printing, which can hide implicit arguments, "
             "universe levels and coercions. Read the linked definitions for the models and bounds.", "",
             " · ".join(f"[{s}](#section-{s.lower()})" for s in group), ""]
    for section, entries in group.items():
        guide += [f'<a id="section-{section.lower()}"></a>', "", f"## {section}", "",
                  "| Declaration | Kind | Build | Source |", "| --- | --- | --- |"]
        for n in entries:
            mod, line, _, _, is_thm = local[n]
            kind = 'theorem' if is_thm else 'construction'
            label = f"{short(mod)}.lean#L{line}"
            link = line_link(mod, line)
            guide.append(f"| [`{short(n)}`](#theorem-{short(n).lower()}) | {kind} | {names[n]} | "
                         f"[{label}]({link}) |")
        guide.append("")
        for n in entries:
            mod, line, _, stmt, _ = local[n]
            upstream, reached = closures[n]
            cite = " ".join(f"[{ids[x]}](DEPENDENCIES.md#{ids[x].lower()})" for x in sorted(upstream))
            guide += [f'<a id="theorem-{short(n).lower()}"></a>', "",
                      f"### [`{short(n)}`]({line_link(mod, line)})", "",
                      "```lean", stmt, "```", "",
                      f"{len(reached)} local declarations including the result. " +
                      (f"External theorems {cite}" if cite else "No tracked external theorem."), ""]
    bound = ["# External theorem index", "",
             f"The [statement index](THEOREMS.md) refers to these {len(ids)} declarations. "
             "The entries link to pinned sources, with line numbers when Lean supplies them.", "",
             "The extractor starts at each audited declaration, follows constants from the type and body "
             "of every reachable local declaration, and records references to theorems in `OAI`, "
             "`Lemmata` and `FixedPointTheorems`. It stops at the project boundary. "
             "This lists direct proof inputs along those paths. It omits imported definitions, instances, "
             "Lean and Mathlib lemmas, and facts used only inside external code. A definition or instance "
             "can itself contain proofs. An empty list therefore makes no assertion about logical independence.", "",
             "These are checked library references. For the separate axiom test see "
             "[verify.py](../verify.py). For the mathematical context see "
             "[the references](../REFERENCES.md). See [third-party sources](../THIRD_PARTY.md) "
             "for the pinned packages and compatibility edits.", "",
             "| ID | Lean theorem | Module |", "| --- | --- | --- |"]
    for n, ref in ids.items():
        mod, line = external[n]
        bound.append(f'| <a id="{ref.lower()}"></a>{ref} | [`{n}`]({line_link(mod, line, True)}) | `{mod}` |')
    print(f"{len(local)} local declarations, {len(names)} displayed declarations, "
          f"{len(ids)} external theorem references.")
    return {"THEOREMS.md": "\n".join(guide).rstrip() + "\n",
            "DEPENDENCIES.md": "\n".join(bound) + "\n"}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    scope = ap.add_mutually_exclusive_group()
    scope.add_argument("--mathlib-only", action="store_true")
    scope.add_argument("--plane", action="store_true")
    scope.add_argument("--full", action="store_true")
    ap.add_argument("--extra-lean", type=Path)
    ap.add_argument("--low-maps", action="store_true",
                    help="Use fewer Mathlib IR mappings (Linux)")
    options = ap.add_mutually_exclusive_group()
    options.add_argument("--write", action="store_true", help="Update docs in the source tree")
    options.add_argument("--check", action="store_true", help="Compare against committed Markdown")
    args = ap.parse_args()
    if (args.write or args.check) and not args.full:
        ap.error("--write and --check require --full")
    lean = str(args.extra_lean.resolve()) if args.extra_lean else "lean"
    target = ROOT / "docs" if args.write or args.check else ROOT / ".lake/index"
    target.mkdir(parents=True, exist_ok=True)
    level = -1 if args.mathlib_only else (2 if args.full else int(args.plane))
    names, imports = read_audits(level)
    with lake_prefix(args.low_maps) as prefix:
        reports = render(names, *collect(lean, names, imports, prefix=prefix))
    for name, value in reports.items():
        path = target / name
        if args.check:
            if path.read_text(encoding="utf8") != value:
                raise SystemExit(f"Index out of date at {path}")
        else:
            path.write_bytes(value.encode("utf8"))
        print(path)


if __name__ == "__main__":
    main()
