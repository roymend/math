"""Create the standalone source ZIP, build from that ZIP and check the PDF.

Requires Python 3.10+, PyMuPDF and a pdfLaTeX installation on PATH.
The source archive contains only TeX inputs and the vector figures.
"""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import argparse
import re
import shutil
import subprocess
import unicodedata

import fitz


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "source"
NAME = "surface-isotopy"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def pack(archive):
    inputs = sorted(SOURCE.glob("*.tex")) + sorted((SOURCE / "figures").glob("*.pdf"))
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as bundle:
        for path in inputs:
            entry = ZipInfo(path.relative_to(SOURCE).as_posix(), (2026, 1, 1, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            data = path.read_bytes()
            if path.suffix == ".tex":
                data = data.replace(b"\r\n", b"\n")
            bundle.writestr(entry, data, compress_type=ZIP_DEFLATED, compresslevel=9)


def compile_tex(folder):
    for turn in range(1, 5):
        run = subprocess.run(
            ["pdflatex", "-no-shell-escape", "-halt-on-error", "-file-line-error",
             "-interaction=nonstopmode", "main.tex"],
            cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
        )
        check(run.returncode == 0, run.stdout.decode("utf-8", "replace")[-3000:])
        log = (folder / "main.log").read_text("utf-8", errors="replace")
        if turn >= 3 and not re.search(r"Rerun (?:to get|LaTeX)|Label\(s\) may have changed", log):
            break
    bad = [line for line in log.splitlines()
           if re.search(r"Warning:|Overfull |Missing character:|multiply defined|undefined references", line)]
    check(not bad, "\n".join(bad))
    print(f"pdfLaTeX passed in {turn} runs")
    return (folder / "main.aux").read_text("utf-8")


def normalize(text):
    return re.sub(r"\W+", "", unicodedata.normalize("NFKC", text).casefold())


def audit(folder, aux):
    chapters = sorted(folder.glob("chapter*.tex"))
    check([p.stem for p in chapters] == [f"chapter{i:02d}" for i in range(22)], "Chapter list changed")
    tex = "\n".join(f.read_text("utf-8") for f in folder.glob("*.tex"))
    labels = Counter(re.findall(r"\\label\{([^}]+)\}", tex))
    check(all(n == 1 for n in labels.values()), "Duplicate labels")
    refs = re.findall(r"\\bibitem\[[^]]+\]\{([^}]+)\}", tex)
    cited = {k for keys in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex)
             for k in keys.split(",")}
    check(len(refs) == len(set(refs)) and set(refs) == cited, "Bibliography mismatch")
    check(not cited.intersection({"I", "II", "III", "IV", "MS"}), "Unconverted self-citation")
    claims = {}
    for key, number in re.findall(
            r"\\(?:assertion|claim)\{(?:\\sref\{st:\d+\.\d+\}\{)?"
            r"(Theorem|Lemma|Corollary|Proposition)[~ ](\d+\.\d+)", tex):
        check(number not in claims, "Duplicate statement " + number)
        claims[number] = key
    pages = dict(re.findall(r"\\newlabel\{st:([^}]+)\}\{\{[^}]*\}\{(\d+)\}", aux))
    check(set(claims) == set(pages), "Missing statement destinations")
    for number, kind, shown in re.findall(
            r"\\sref\{st:([^}]+)\}\{(Theorem|Lemma|Corollary|Proposition)s?[~ ](\d+\.\d+)", tex):
        check(shown == number and kind == claims[number], "Mislabeled reference " + number)

    with fitz.open(folder / "main.pdf") as pdf:
        texts = [p.get_text() for p in pdf]
        check(all(t.strip() and "??" not in t and "\ufffd" not in t for t in texts),
              "Empty page, missing glyph or unresolved reference")
        for number, kind in claims.items():
            page = int(pages[number])
            pattern = rf"\b{kind}\s+{re.escape(number)}(?!\d)"
            check(re.search(pattern, texts[page - 1]), f"{kind} {number} absent from p. {page}")
        toc = pdf.get_toc()
        for _, title, page in toc:
            check(1 <= page <= len(pdf), "Invalid bookmark " + title)
            if title != "Title and abstract":
                check(normalize(title) in normalize(texts[page - 1]), "Misplaced bookmark " + title)
        refs_in_pdf = set()
        links = 0
        for page in pdf:
            for link in page.get_links():
                if link["kind"] == fitz.LINK_URI:
                    check(link["uri"].startswith(("https://", "http://")), "Non-web link")
                    continue
                links += 1
                check(0 <= link.get("page", -1) < len(pdf), f"Unresolved link on p. {page.number+1}")
                name = link.get("nameddest", "")
                if name.startswith("cite."):
                    refs_in_pdf.add(name[5:])
            for x0, y0, x1, y1, *_ in page.get_text("words"):
                check(x0 >= 0 and y0 >= 0 and x1 <= page.rect.width and y1 <= page.rect.height,
                      f"Out-of-page text on p. {page.number+1}")
            # Exercise the renderer even on pages with no links or illustrations.
            pix = page.get_pixmap(matrix=fitz.Matrix(0.6, 0.6), colorspace=fitz.csGRAY)
            check(min(pix.samples) < 240, "Empty rendering")
        if refs_in_pdf:
            check(refs_in_pdf == cited, "Citation destination mismatch")
        print(f"{len(pdf)} pages, {len(toc)} bookmarks, {links} internal links")
        print(f"{len(claims)} numbered statements, {len(refs)} bibliography entries")
        for n in ("17.1", "18.1", "19.1", "19.6", "20.1", "20.2", "21.1", "21.8"):
            print(f"{claims[n]} {n} on p. {pages[n]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="surface-isotopy-") as work:
        work = Path(work)
        archive = work / f"{NAME}-source.zip"
        pack(archive)
        extracted = work / "article"
        with ZipFile(archive) as z:
            z.extractall(extracted)
        audit(extracted, compile_tex(extracted))
        args.output.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(extracted / "main.pdf", args.output / f"{NAME}.pdf")
        shutil.copyfile(archive, args.output / archive.name)


if __name__ == "__main__":
    main()
