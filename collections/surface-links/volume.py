"""Assemble Links of surfaces from its typeset parts. Requires PyMuPDF and Tectonic."""
import argparse
from contextlib import ExitStack
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.parse import urlsplit

import pymupdf as pdf


HERE = Path(__file__).resolve().parent
TOPOLOGY = HERE.parents[1] / "geometric-topology"
LINKS = TOPOLOGY / "surface-links"
PAPERS = LINKS / "papers"
MS = TOPOLOGY / "surface-isotopy" / "isotopy.pdf"
PARTS = [
    ("I", "Prescribed maps of surface links", PAPERS / "01-prescribed-maps.pdf"),
    ("II", "Torus equations for surface links", PAPERS / "02-torus-equations.pdf"),
    ("III", "Simultaneous isotopy of surface links", PAPERS / "03-simultaneous-isotopy.pdf"),
    ("IV", "A complete group invariant for surface links", PAPERS / "04-marked-diagrams.pdf"),
    ("MS", "Isotopy of connected surfaces in three-space and the three-sphere", MS),
]
OUTPUT = HERE / "Links-of-Surfaces.pdf"


def build_guide(work):
    for src in (HERE / "guide.tex", HERE / "cover.pdf", LINKS / "source" / "layout.tex"):
        shutil.copy(src, work)
    subprocess.run(["tectonic", "--untrusted", "--keep-logs", "guide.tex"], cwd=work, check=True)
    log = (work / "guide.log").read_text(encoding="utf-8")
    trouble = re.findall(r"^.*(?:Overfull|Underfull|Warning:|Missing character:|^! ).*$", log, re.M)
    if trouble:
        raise ValueError("\n".join(trouble))
    return work / "guide.pdf"


def top(y):
    # Leave the running head visible for a destination at the start of a page.
    return 0 if y < 116 else y - 12


def destination(doc, link):
    """XeTeX named destinations store y measured from the bottom of the page."""
    n = link["page"]
    if "nameddest" in link:
        y = doc[n].rect.height - link["to"].y
    else:
        y = link["to"].y
    if not 0 <= n < len(doc) or not 0 <= y <= doc[n].rect.height:
        raise ValueError(link)
    return n, top(y)


def go(rect, page, y=0):
    return {"from": rect, "kind": pdf.LINK_GOTO, "page": page, "to": pdf.Point(0, y)}


def convert(link, doc, start, by_name):
    rect = link["from"]
    if link["kind"] in (pdf.LINK_NAMED, pdf.LINK_GOTO):
        n, y = destination(doc, link)
        return go(rect, start + n, y)
    if link["kind"] != pdf.LINK_URI:
        raise ValueError(link)
    uri = link["uri"]
    target = urlsplit(uri)
    if target.netloc == "github.com" and target.path.startswith("/roymend/math/"):
        name = target.path.rsplit("/", 1)[-1]
        if name == "surface-isotopy" and "/tree/" in target.path:
            name = MS.name
        if name in by_name:
            offset, length = by_name[name]
            page = int(target.fragment.removeprefix("page=") or "1")
            if not 1 <= page <= length:
                raise ValueError(uri)
            return go(rect, offset + page - 1)
        if name.endswith(".pdf"):
            raise ValueError(uri)
    return {"from": rect, "kind": pdf.LINK_URI, "uri": uri}


def assemble(guide, output, stack):
    parts = [("Guide", "Links of surfaces", guide), *PARTS]
    volume = stack.enter_context(pdf.open())
    by_name, documents, outline, labels = {}, [], [], []
    for code, title, path in parts:
        src = stack.enter_context(pdf.open(path))
        start = len(volume)
        by_name[path.name] = start, len(src)
        documents.append((start, src))
        volume.insert_pdf(src, links=False, annots=False)
        # Keep the original page labels (including the roman preliminaries of MS).
        rules = src.get_page_labels() or [dict(startpage=0, style="D", firstpagenum=1)]
        for rule in rules:
            labels.append(dict(rule, startpage=start + rule["startpage"], prefix=code + "-"))
        for i, (depth, heading, number, link) in enumerate(src.get_toc(simple=False)):
            n, y = destination(src, link)
            if number != n + 1:
                raise ValueError(heading)
            if code != "Guide":
                if i == 0:
                    depth, heading = 1, code + "   " + title
                else:
                    depth += 1
            outline.append([depth, heading, start + number, y])

    expected = []
    for offset, src in documents:
        for original in src:
            page = volume[offset + original.number]
            actions = [convert(l, src, offset, by_name) for l in original.get_links()]
            if offset:
                # Only add hit areas in the margins. Leave the printed works unchanged.
                for rect, target in [(pdf.Rect(275, 737, 337, 771), 1),
                                     (pdf.Rect(80, 32, 532, 61), 2)]:
                    if any(rect.intersects(l["from"]) for l in actions):
                        raise ValueError(f"Margin collision on page {page.number + 1}")
                    actions.append(go(rect, target))
            for action in actions:
                page.insert_link(action)
            expected.append(actions)
    volume.set_page_labels(labels)
    volume.set_toc(outline, collapse=1)
    volume.set_metadata({
        "title": "Links of surfaces",
        "subject": "Simultaneous isotopy in three-space and the three-sphere",
        "keywords": "surface links, 3-manifolds, isotopy, boundary maps, group diagrams",
        "creator": "Tectonic and PyMuPDF",
    })
    volume.save(output, garbage=4, deflate=True, no_new_id=True)
    check(output, documents, expected, outline)


def check(output, documents, expected, outline):
    with pdf.open(output) as book:
        if len(book) != len(expected) or book.get_toc() != [item[:3] for item in outline]:
            raise ValueError("Page or bookmark mismatch")
        for start, src in documents:
            for p in src:
                q = book[start + p.number]
                if p.get_pixmap().digest != q.get_pixmap().digest or p.get_text() != q.get_text():
                    raise ValueError(f"Printed page changed at {q.number + 1}")
                for a, b in zip(expected[q.number], q.get_links(), strict=True):
                    if (a["kind"] != b["kind"] or a.get("page") != b.get("page")
                            or a.get("uri") != b.get("uri")
                            or max(abs(x - y) for x, y in zip(a["from"], b["from"])) > .01
                            or ("to" in a and abs(a["to"].y - b["to"].y) > .01)):
                        raise ValueError(f"Link mismatch at {q.number + 1}: {a} / {b}")
        print(f"Verified {len(book)} pages, {len(outline)} bookmarks, "
              f"{sum(map(len, expected))} links.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--guide", type=Path, help="Use an already typeset copy of guide.pdf")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    if args.output.resolve() in {part[2].resolve() for part in PARTS}:
        parser.error("The output must be a separate file.")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        with ExitStack() as stack:
            assemble(args.guide or build_guide(work), work / "book.pdf", stack)
        shutil.copyfile(work / "book.pdf", args.output)
    print(args.output)


if __name__ == "__main__":
    main()
