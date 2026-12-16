"""Build or check the papers. No part of this program runs Lean."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

import check_certificates
import check_parity
import concordance
from indexing import annotate, fingerprint, load_catalog, page_map, read, require
from paths import ROOT, TOOLS, VOLUME, article, pdf_path
from volume import combine, layout, verify_volume


METADATA = TOOLS / "page-map.json"
BAD_LOG = re.compile(r"^(?:!|.*[Ww]arning:|Overfull|Underfull|Missing character:)", re.M)


def compile_articles(cat, work, cached):
    command = ["tectonic"]
    if cached:
        command.append("-C")
    command += ["--untrusted", "--keep-logs", "-k", "-o", str(work)]
    for a in cat["papers"]:
        slug = a["slug"]
        print(f"Compiling {slug}", flush=True)
        proc = subprocess.run(command + [str(article(a))],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", errors="replace", cwd=ROOT)
        require(proc.returncode == 0, proc.stdout)
        log = (work / (slug + ".log")).read_text(encoding="utf-8", errors="replace")
        flags = [line for line in log.splitlines() if BAD_LOG.match(line)]
        require(not flags, f"{slug} TeX diagnostics {flags[:6]}")


def check(cat):
    saved = json.loads(read(METADATA))
    require(saved["volume"] == fingerprint(ROOT / VOLUME), "Collection PDF changed")
    annotate(cat, None, saved["papers"])
    layout(cat, None)
    verify_volume(cat, None, ROOT / VOLUME)
    concordance.build(cat, check=True)
    entries = [t for a in cat["papers"] for g in a["groups"] for t in g["items"]]
    print(f"Both indexes match all {len(entries)} audited entries in {len(cat['papers'])} papers.")


def assemble(cat, work):
    mapping = page_map(cat, work)
    annotate(cat, work, mapping)
    layout(cat, work)
    combine(cat, work, work / VOLUME)
    verify_volume(cat, work, work / VOLUME)
    for a in cat["papers"]:
        shutil.copyfile(pdf_path(a, work), pdf_path(a))
    shutil.copyfile(work / VOLUME, ROOT / VOLUME)
    saved = {"volume": fingerprint(ROOT / VOLUME), "papers": mapping}
    METADATA.write_text(json.dumps(saved, indent=2) + "\n", encoding="utf-8", newline="\n")
    concordance.build(cat)


def main():
    if not __debug__:
        raise SystemExit("Please run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="Check the published files without TeX")
    mode.add_argument("--cached", action="store_true", help="Use only locally cached TeX resources")
    args = parser.parse_args()
    check_certificates.run()
    check_parity.run()
    if not args.check:
        with TemporaryDirectory(prefix="paper-build-") as temporary:
            work = Path(temporary)
            cat = load_catalog()
            compile_articles(cat, work, args.cached)
            assemble(cat, work)
    check(load_catalog())


if __name__ == "__main__":
    main()
