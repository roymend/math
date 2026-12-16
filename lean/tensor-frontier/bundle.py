"""Validate a TensorFrontier source tree and optionally bundle or compare a ZIP.

Only the named project files and local Lean proof modules are included.
All checks use the Python standard library. This does not run Lean.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import posixpath
import re
from urllib.parse import unquote, urlsplit
import zipfile

import inventory
import prepare
import verify

ROOT = prepare.ROOT
TOP = "TensorFrontier"
MANIFEST = "SOURCE.sha256"
REQUIRED = """
.gitattributes .gitignore lean-toolchain lake-manifest.json lakefile.toml
README.md REFERENCES.md STATUS.md THIRD_PARTY.md licenses/Apache-2.0.txt
docs/BUILD.md docs/PROOFS.md docs/RECTANGLES.md docs/PARITY.md docs/THEOREMS.md docs/DEPENDENCIES.md
Audit.lean AuditMathlib.lean AuditPlane.lean AuditFull.lean TensorFrontier.lean Full.lean
build_full.py compat.py prepare.py lowmaps.py verify.py inventory.py replay.py bundle.py
tools/Inventory.lean tools/CheckProof.lean tools/test_release.py
tools/reader.py tools/reader.html tools/guide.json
""".split()
DIGEST_FILES = {f for f in REQUIRED if (f.endswith((".lean", ".py", ".toml", ".json"))
                                      or f == "lean-toolchain")} - {
    "bundle.py", "tools/test_release.py", "tools/reader.py", "tools/guide.json"
}
URL = re.compile(r"\]\(([^\s)]+)\)")
ANCHOR = re.compile(r'<a id="([^"]+)"></a>')
SOURCE_MODULE = re.compile(r"TensorFrontier/[A-Za-z][A-Za-z0-9_]*\.lean")


def require(cond, reason):
    if not cond:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def files():
    modules = {p.relative_to(ROOT).as_posix()
               for p in (ROOT / TOP).rglob("*.lean")}
    require(modules and all(map(SOURCE_MODULE.fullmatch, modules)), "Unexpected module path")
    expected = set(REQUIRED) | modules
    for glb in ("*.lean", "*.py", "tools/*.lean", "tools/*.py", "tools/*.html", "tools/*.json", "docs/*.md", "*.md"):
        for p in ROOT.glob(glb):
            require(p.relative_to(ROOT).as_posix() in expected, f"Unlisted source {p}")
    result = {}
    for name in sorted(expected):
        path = ROOT / name
        require(path.is_file() and path.resolve() == path, f"Missing or linked file {name}")
        data = path.read_bytes()
        require(data and b"\x00" not in data and b"\r" not in data, f"Check encoding of {name}")
        data.decode("utf8")
        result[name] = data
    return result


def closure(contents, start):
    seen, stack = set(), [start]
    while stack:
        f = stack.pop()
        if f in seen:
            continue
        require(f in contents, f"Missing import {f}")
        seen.add(f)
        for item in prepare.dependencies(contents[f]):
            if item.split("/")[0] in ("TensorFrontier", "TensorFrontier.lean"):
                stack.append(item)
    return seen


def check_lean(contents):
    verify.check_sources()
    local = {s for s in contents if SOURCE_MODULE.fullmatch(s)}
    included = closure(contents, "Full.lean")
    require(local | {"Full.lean", "TensorFrontier.lean"} == included,
            f"Files outside the full proof graph: {sorted(local - included)}")
    for name in included:
        for mod in re.findall(rb"^(?:public +)?(?:meta +)?import +(\S+)", contents[name], re.M):
            prefix = mod.decode().split(".")[0]
            require(prefix in {TOP, "Mathlib", "Lean", "Std", *prepare.SOURCES},
                    f"Unknown import {mod!r} in {name}")
    audits, _ = inventory.read_audits(2)
    indexes = contents["docs/THEOREMS.md"].decode()
    wanted = {f"theorem-{inventory.short(n).lower()}" for n in audits}
    reported = {n for n in ANCHOR.findall(indexes) if n.startswith("theorem-")}
    require(len(audits) == len(wanted) and wanted == reported, "Audit/index mismatch")
    manifest = json.loads(contents["lake-manifest.json"])
    for item in manifest["packages"]:
        require(item["type"] == "git" and re.fullmatch("[a-f0-9]{40}", item["rev"]),
                f"Unexpected Lake dependency {item['name']}")
        if item["name"] == "mathlib":
            require(item["rev"].encode() in contents["lakefile.toml"], "Mathlib revision mismatch")
    print(f"Verified inclusion of {len(local)} local modules and {len(audits)} audit entries.")


def markdown(data):
    # Ignore Lean snippets and shell examples when checking links.
    return re.sub(r"^```[^\n]*\n.*?^```\s*$", "",
                  data.decode("utf8"), flags=re.M | re.S)


def check_links(contents):
    docs = {f: markdown(data) for f, data in contents.items() if f.endswith(".md")}
    anchors = {}
    for f, s in docs.items():
        ids = ANCHOR.findall(s)
        require(len(ids) == len(set(ids)), f"Duplicate anchors in {f}")
        anchors[f] = set(ids)
    counts = {f: len(data.splitlines()) for f, data in contents.items()}
    count = 0
    for f, s in docs.items():
        for link in URL.findall(s):
            href = urlsplit(link)
            if href.scheme in ("https", "http"):
                continue
            error = f"Broken link in {f} to {link}"
            require(not href.scheme and not href.netloc, error)
            rel = unquote(href.path)
            dest = posixpath.normpath(posixpath.join(posixpath.dirname(f), rel)) if rel else f
            require(dest in contents, error)
            tag = unquote(href.fragment)
            if tag:
                if m := re.fullmatch(r"L(\d+)", tag):
                    require(1 <= int(m[1]) <= counts[dest], error)
                else:
                    require(tag in anchors.get(dest, set()), error)
            count += 1
    print(f"Validated {count} internal links in {len(docs)} Markdown files.")


def manifest(items):
    return "".join(f"{digest(data)}  {f}\n" for f, data in sorted(items.items())).encode("utf8")


def archive(contents, path):
    # Exclusive creation prevents overwriting an earlier release.
    with zipfile.ZipFile(path, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(contents.items()):
            info = zipfile.ZipInfo(f"{TOP}/{name}", date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)


def compare(contents, path):
    with zipfile.ZipFile(path, "r") as z:
        expected = {f"{TOP}/{name}": data for name, data in contents.items()}
        require(sorted(z.namelist()) == sorted(expected), "ZIP members differ from source list")
        for info in z.infolist():
            data = expected[info.filename]
            require(info.file_size == len(data) and (info.external_attr >> 16) == 0o100644,
                    f"ZIP file type or length mismatch for {info.filename}")
            require(z.read(info) == data, f"ZIP source mismatch for {info.filename}")
    print(f"Verified {len(contents)} ZIP members. SHA-256 {digest(path.read_bytes())}  {path}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    opt = ap.add_mutually_exclusive_group()
    opt.add_argument("--output", type=Path, help="Write a new ZIP, then compare it with the source")
    opt.add_argument("--check-zip", type=Path, help="Compare the named ZIP with this directory")
    args = ap.parse_args()
    contents = files()
    check_lean(contents)
    check_links(contents)
    build = {f: data for f, data in contents.items()
             if f in DIGEST_FILES or SOURCE_MODULE.fullmatch(f)}
    fingerprint = digest(manifest(build))
    print(f"Build input fingerprint {fingerprint}")
    contents[MANIFEST] = manifest(contents)
    if args.output:
        archive(contents, args.output)
    if path := args.output or args.check_zip:
        compare(contents, path)


if __name__ == "__main__":
    main()
