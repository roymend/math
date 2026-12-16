"""Build a self-contained proof reader after a full verification.

From the project directory run
    python3 -B tools/reader.py --output ../proof-reader.html
Add --low-maps for the reduced Linux mapping count described in docs/BUILD.md.
No part of the proof check depends on the reader.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import bundle
import inventory
from lowmaps import lake_prefix
import verify

ROOT = inventory.ROOT


def axiom_lists(names, prefix):
    src = "import Full\n" + "".join(f"#print axioms {n}\n" for n in names)
    with TemporaryDirectory(dir=ROOT / ".lake") as folder:
        path = Path(folder) / "CheckAxioms.lean"
        path.write_bytes(src.encode("utf8"))
        check = subprocess.run([*prefix, "lean", str(path)], cwd=ROOT,
                               capture_output=True, encoding="utf8")
        if check.returncode:
            sys.exit(check.stdout + check.stderr)
    verify.assert_audit(src, check.stdout)
    return {n: sorted(a.strip() for a in axs.split(",") if a.strip())
            for n, axs in verify.REPORT.findall(check.stdout)}


def catalog(low_maps):
    files = bundle.files()
    inputs = {f: data for f, data in files.items()
              if f in bundle.DIGEST_FILES or bundle.SOURCE_MODULE.fullmatch(f)}
    names, imports = inventory.read_audits(2)
    with lake_prefix(low_maps) as prefix:
        local, external = inventory.collect("lean", names, imports, prefix=prefix)
        axioms = axiom_lists(names, prefix)
    for file, report in inventory.render(names, local, external).items():
        if files[f"docs/{file}"].decode("utf8") != report:
            sys.exit(f"Stale {file}. Run inventory.py --full --check.")
    # The explorer stops at the same library boundary as DEPENDENCIES.md.
    refs, reached = set(), set()
    for name in names:
        used, found = inventory.dependencies(name, local, external)
        refs.update(used)
        reached.update(found)
    order = sorted(reached) + sorted(refs)
    index = {n: i for i, n in enumerate(order)}
    sources = {m: files[inventory.source_file(m)].decode("utf8")
               for m in sorted(inventory.local_modules(imports))}
    nodes = []
    for name in sorted(reached):
        mod, line, deps, _, is_thm = local[name]
        if not 0 <= line <= len(sources[mod].splitlines()):
            raise ValueError(f"Invalid source line for {name}")
        nodes.append({"name": name, "mod": mod, "line": line, "theorem": is_thm,
                      "deps": sorted(index[d] for d in deps)})
    for i, name in enumerate(sorted(refs), 1):
        mod, line = external[name]
        url = inventory.line_link(mod, line, True)
        if not url.startswith("https://github.com/"):
            raise ValueError(f"Unexpected link for {name}")
        nodes.append({"name": name, "mod": mod, "line": line, "url": url,
                      "ref": f"E{i:03d}"})
    entries = [{"id": index[n], "scope": names[n], "type": local[n][3],
                "axioms": axioms[n]} for n in sorted(names)]
    return {"entries": entries, "nodes": nodes, "sources": sources,
            "fingerprint": bundle.digest(bundle.manifest(inputs)),
            "lean": files["lean-toolchain"].decode("utf8").strip()}


def render(data):
    guide = json.loads((HERE / "guide.json").read_text(encoding="utf8"))
    audited = {inventory.short(data["nodes"][e["id"]]["name"]) for e in data["entries"]}
    selected = [g["name"] for g in guide]
    linked = {n for g in guide for n in g["related"]} | set(selected)
    if not selected or len(set(selected)) != len(selected) or not linked <= audited:
        raise ValueError(f"Invalid or duplicate selected entry. Unknown {linked - audited}")
    for entry in guide:
        if "citation" in entry and not entry["citation"][1].startswith("https://"):
            raise ValueError("Unexpected paper URL")
    payload = json.dumps({**data, "guide": guide}, ensure_ascii=False,
                         separators=(",", ":"), sort_keys=True)
    # Keep all source text inert even inside the script raw-text element.
    payload = payload.replace("<", r"\u003c")
    template = (HERE / "reader.html").read_text(encoding="utf8")
    if template.count("@@CATALOG@@") != 1:
        raise ValueError("Expected one reader data slot")
    return template.replace("@@CATALOG@@", payload).encode("utf8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="New HTML file")
    parser.add_argument("--low-maps", action="store_true")
    args = parser.parse_args()
    if args.output.exists():
        parser.error("Choose a new output path")
    html = render(catalog(args.low_maps))
    with args.output.open("xb") as out:
        out.write(html)
    print(f"SHA-256 {bundle.digest(html)}  {args.output}")


if __name__ == "__main__":
    main()
