"""Combine standalone articles without retaining conflicting PDF destination names."""
from __future__ import annotations

from collections import Counter
from math import cos, pi, sin
import re
import unicodedata

import fitz

from indexing import require
from paths import COLLECTION, CONCORDANCE, github_pdf, pdf_path

WIDTH, HEIGHT = 595.28, 841.89
FRONT = 5
LEFT, RIGHT = 58, WIDTH - 58


def color(hexcode):
    return tuple(n / 255 for n in bytes.fromhex(hexcode))


INK = color("16334A")
JADE = color("00695F")
SLATE = color("455F72")
FOG = color("ADBFCA")
WHITE = (1, 1, 1)
FONTS = {k: fitz.Font(fontname=key) for k, key in
         {"regular": "tiro", "bold": "tibo", "italic": "tiit",
          "sans": "helv", "strong": "hebo"}.items()}


def put(page, x, y, s, sz=11, font="sans", rgb=INK, align="left"):
    f = FONTS[font]
    w = f.text_length(s, fontsize=sz)
    require(all(f.has_glyph(ord(c)) for c in s), "Missing glyph in " + s)
    if align == "right":
        x -= w
    if align == "center":
        x -= w / 2
    require(32 < x and x + w < WIDTH - 32, "Out of line on front page " + s)
    page.insert_text((x, y), s, fontname="V" + font, fontfile=None,
                     fontsize=sz, color=rgb)
    return w


def paragraph(page, x, y, s, width, sz=12, font="regular", rgb=INK, leading=16):
    line = ""
    for word in s.split():
        test = (line + " " + word).strip()
        if FONTS[font].text_length(test, fontsize=sz) > width:
            require(line, "Long word on front page")
            put(page, x, y, line, sz, font, rgb)
            line, y = word, y + leading
        else:
            line = test
    if line:
        put(page, x, y, line, sz, font, rgb)
    return y


def rule(p, y, w=.55, c=FOG):
    p.draw_line((LEFT, y), (RIGHT, y), color=c, width=w)


def goto(page, rect, number, y=0):
    # Page arguments outside PyMuPDF are one-based.
    page.insert_link({"kind": fitz.LINK_GOTO, "from": fitz.Rect(rect), "page": number - 1,
                      "to": fitz.Point(0, max(0, y)), "zoom": 0})


def top(p, label, num):
    put(p, LEFT, 55, label, 9, "strong", JADE)
    put(p, RIGHT, 55, str(num), 10, "strong", SLATE, "right")
    rule(p, 68, 1.2, JADE)
    put(p, LEFT, 797, "Reading guide", 9, "strong", JADE)
    goto(p, (LEFT - 2, 781, LEFT + 80, 804), 2)
    for j, part in enumerate(("Geometry", "Arithmetic", "Approximation")):
        x = RIGHT - [176, 96, 0][j]
        w = put(p, x, 797, part, 9, "strong", JADE, "right")
        goto(p, (x - w - 5, 781, x + 4, 804), j + 3)
    rule(p, 775)


def cover(p, cat):
    rule(p, 63, 1.8, JADE)
    put(p, LEFT, 86, "RESEARCH PAPERS     /     I – XVII", 10, "strong", JADE)
    put(p, RIGHT, 86, cat["date"], 10, "sans", SLATE, "right")
    put(p, LEFT, 161, "Tensor Geometry", 43, "bold")
    put(p, LEFT, 211, "and Classical Complexity", 43, "bold")
    put(p, LEFT + 1, 247, "Spectral distances, arithmetic lower bounds and graph approximation",
        14.5, "italic", SLATE)
    # The complement of C11. Each color records a cyclic distance.
    n, rad = 11, 152
    pts = [(WIDTH / 2 + rad * sin(2 * pi * j / n), 456 - rad * cos(2 * pi * j / n))
           for j in range(n)]
    for step, shade, size in [(5, "99B3C2", .85), (4, "648DA0", .92),
                              (3, "137D79", 1.1), (2, "17485D", 1.45)]:
        for j in range(n):
            p.draw_line(pts[j], pts[(j + step) % n], color=color(shade), width=size)
    for v in pts:
        p.draw_circle(v, 4.35, color=WHITE, width=1, fill=INK)
    put(p, WIDTH / 2, 644, "The complement of the eleven-cycle", 13, "bold", INK, "center")
    put(p, WIDTH / 2, 663, "A wire joins every nonconsecutive pair. See paper II.", 10,
        "sans", SLATE, "center")
    goto(p, (125, 290, 470, 671), cat["papers"][1]["start"])
    rule(p, 712)
    put(p, LEFT, 744, "AI-assisted research manuscripts", 12, "strong")
    put(p, LEFT, 765, "Accompanied by formal proofs in Lean 4", 11, "sans", SLATE)
    put(p, RIGHT, 755, "Reading guide    ›", 12, "strong", JADE, "right")
    goto(p, (391, 729, RIGHT + 3, 774), 2)


def guide(p):
    top(p, "TENSOR GEOMETRY AND CLASSICAL COMPLEXITY", 2)
    put(p, LEFT, 115, "A reading guide", 30, "bold")
    y = paragraph(p, LEFT, 151,
        "Suppose two parties need to hold the same bit. The tensor of this requirement "
        "is the two-by-two identity matrix. Its rank is two. A spectral point assigns "
        "it a logarithmic value, called a price, that acts as the distance between the "
        "two parties. More elaborate patterns of shared data now raise geometric questions.",
        RIGHT - LEFT, 13.1, "regular", INK, 17)
    paths = [
        ("I – IV", "How much does geometry determine?",
         "Paper I gives the price rules used throughout. Paper II recovers an exact rank "
         "exponent by selecting a vertex of an odd polygon. Paper III shows why a "
         "geometric upper bound can be too large to compare with the usual cut relaxation. "
         "Paper IV asks how much one extra index can add."),
        ("V – XIII", "Which polynomials are expensive?",
         "Read V and VI for arithmetic clique lower bounds over arbitrary fields. "
         "Read VII and VIII for graph widths and cancellation. Papers IX and X treat "
         "symmetry. Paper XI is a short independent entry point for subgraph counting, "
         "followed by two regimes in XII and XIII. Arithmetic class separations here "
         "concern formal polynomials."),
        ("XIV – XVII", "Where does the hardness assumption enter?",
         "Paper XIV gives exact identities. XV sets up the approximation problem and "
         "separate cut-based transfers. For the numerical result, start with the "
         "bounded-degree Label Cover premise in XVII. The reduction goes from games "
         "to parity in XVII, from parity to cuts in XVI and from cuts to tensor exponents "
         "using XIV and XV. The graph describes a tensor of growing order."),
    ]
    y += 31
    for j, (ids, heading, desc) in enumerate(paths):
        rule(p, y)
        put(p, LEFT, y + 27, ids, 10, "strong", JADE)
        put(p, LEFT + 77, y + 27, heading, 15.4, "bold")
        end = paragraph(p, LEFT + 77, y + 47, desc, RIGHT - LEFT - 77,
                        11.7, "regular", SLATE, 15.2)
        goto(p, (LEFT - 1, y + 2, RIGHT + 1, end + 7), 3 + j)
        y = end + 24
    require(y < 641, f"Guide ends too low at {y}")
    rule(p, y, 1, JADE)
    put(p, LEFT, y + 26, "Using this edition", 13.5, "bold")
    y = paragraph(p, LEFT, y + 46,
        "Choose a part above, then select a title. Each paper has its own numbering and references. "
        "Click its running header to return to the part contents. In the bibliography, a reference "
        "to another paper in this collection opens that paper.", RIGHT - LEFT, 11.3, "regular", SLATE, 14.2)
    y = paragraph(p, LEFT, y + 24,
        "The companion concordance matches 484 formal entries to the arguments, including definitions "
        "and intermediate steps. Lean checks formal statements under their hypotheses. The exposition, "
        "identification of prior questions and interpretation of the models require mathematical review.",
        RIGHT - LEFT, 11.3, "regular", SLATE, 14.2)
    require(y < 759, f"Guide text ends too low at {y}")


def contents(p, cat, part):
    top(p, f"CONTENTS     /     PART {part}", 2 + part)
    put(p, LEFT, 114, cat["parts"][part - 1], 27, "bold")
    put(p, LEFT, 145, "PAPER", 8.3, "strong", SLATE)
    put(p, RIGHT, 145, "VOLUME PAGE", 8.3, "strong", SLATE, "right")
    rows = [a for a in cat["papers"] if a["part"] == part]
    tight = part == 2
    pitch = 608 / len(rows)
    for j, a in enumerate(rows):
        top_y = 155 + pitch * j
        rule(p, top_y)
        y = top_y + (23 if tight else 29)
        x = LEFT + (37 if tight else 47)
        put(p, LEFT, y, a["roman"], 10.3, "strong", JADE)
        put(p, RIGHT, y, str(a["start"]), 11, "strong", JADE, "right")
        title = a["title"]
        size = 12.45 if tight else 16.3
        width = RIGHT - x - 35
        if FONTS["bold"].text_length(title, fontsize=size) > width:
            split = min((m.start() for m in re.finditer(" ", title)),
                        key=lambda i: max(FONTS["bold"].text_length(t, fontsize=size)
                                          for t in (title[:i], title[i + 1:])))
            width = max(FONTS["bold"].text_length(t, fontsize=size)
                        for t in (title[:split], title[split + 1:])) + .01
        end = paragraph(p, x, y, title, width, size, "bold", INK, 14.4 if tight else 18.6)
        end = paragraph(p, x, end + (18 if tight else 23), a["summary"], RIGHT - x - 12,
                        10.7 if tight else 12.25, "regular", SLATE, 12.6 if tight else 15.4)
        if a["detail"]:
            end = paragraph(p, x, end + 22, a["detail"], RIGHT - x - 12,
                            11.6, "italic", JADE, 14.4)
        require(end < top_y + pitch - 5, f"Row overflow {a['slug']} by {end - top_y - pitch}")
        goto(p, (LEFT - 1, top_y + 1, RIGHT + 1, top_y + pitch - 1), a["start"])


def make_frontmatter(dest, cat):
    for _ in range(FRONT):
        dest.new_page(width=WIDTH, height=HEIGHT)
    for page in dest:
        for k, f in FONTS.items():
            page.insert_font(fontname="V" + k, fontbuffer=f.buffer)


def fill_frontmatter(dest, cat):
    cover(dest[0], cat)
    guide(dest[1])
    for part in (1, 2, 3):
        contents(dest[1 + part], cat, part)


def clean(text):
    return "".join(c for c in unicodedata.normalize("NFKC", text) if c.isalnum()).lower()


def verify_article(a, doc):
    slug = a["slug"]
    named = doc.resolve_names()
    require(doc.metadata["title"] == a["title"], slug + " PDF title")
    urls = set()
    fonts = {f[0] for page in doc for f in page.get_fonts()}
    require(fonts and all(doc.extract_font(x)[3] for x in fonts), slug + " unembedded font")
    content = []
    for page in doc:
        t = page.get_text()
        require(t.strip() and "??" not in t and "\ufffd" not in t, slug + " text")
        require(not re.search(r'file://|/Users/|\\Users\\|/home/', t), slug + " private path")
        content.append(clean(t))
        for box in page.get_text("blocks"):
            require(box[0] > 69 and box[1] > 30 and box[2] < 526 and box[3] < 782,
                    f"Check layout in {slug}, page {page.number + 1} near {box[4][:50]}")
        for link in page.get_links():
            if link["kind"] == fitz.LINK_URI:
                urls.add(link["uri"])
            else:
                require(link["kind"] == fitz.LINK_NAMED and
                        link.get("nameddest") in named and "to" in link, f"{slug} destination")
                require(0 <= link["page"] < len(doc), slug + " link range")
    require(urls == set(a["urls"]), f"{slug} PDF links differ from LaTeX {urls ^ set(a['urls'])}")
    for group in a["anchors"].values():
        v = named[group["dest"]]
        require(v["page"] + 1 == group["page"],
                f'{slug} inconsistent page at {group["location"]}')
    for title, tag in a["named"].items():
        if tag.startswith("theorem."):
            page = doc[named[tag]["page"]]
            require(any(rect.x0 < 88 for rect in page.search_for(title)),
                    f"{slug} missing heading {title}")
    for level, text, pg in doc.get_toc():
        require(clean(text)[:24] in content[pg - 1], f"{slug} misplaced heading {text}")


def layout(cat, directory):
    next_page = FRONT + 1
    for a in cat["papers"]:
        with fitz.open(pdf_path(a, directory)) as src:
            verify_article(a, src)
            a["count"] = len(src)
            a["start"] = next_page
            next_page += len(src)
    return next_page - 1


def position(h, v):
    # The source's named destinations use unrotated PDF coordinates.
    return max(0, h - v["to"][1] - 18)


def refs(src, paper, cat):
    """Resolve bibliography article numbers to the corresponding text blocks."""
    dest = src.resolve_names()
    for key, target in paper["links"].items():
        d = dest["cite." + key]
        page = src[d["page"]]
        y = page.rect.height - d["to"][1]
        words = page.get_text("words")
        match = [w for w in words if w[0] < 119 and abs(w[1] - y) < 8 and w[4].startswith("[")]
        require(len(match) == 1, "Check citation " + key + " in " + paper["slug"])
        block = match[0][-3]
        group = [w for w in words if w[-3] == block]
        item = cat["papers"][target - 1]
        text = " ".join(w[4] for w in group)
        require(clean(item["title"]) in clean(text) and
                text.endswith("paper " + item["roman"] + ", 2026."), text)
        rect = fitz.Rect(min(w[0] for w in group) - 1, min(w[1] for w in group) - .6,
                         max(w[2] for w in group) + 1, max(w[3] for w in group) + .6)
        yield d["page"], rect, item["start"]


def links(src, paper, cat):
    start = paper["start"]
    # The volume replaces web navigation with local links to its contents and papers.
    local_links = {COLLECTION, f'{CONCORDANCE}#paper-{paper["id"]}'}
    local_links.update(github_pdf(cat["papers"][i - 1]) for i in paper["links"].values())
    for page in src:
        local = page.number
        box = (80, 94, 515, 121) if local == 0 else (80, 34, 515, 60)
        yield local, box, paper["part"] + 2, 0
        for link in page.get_links():
            if link["kind"] == fitz.LINK_URI:
                if link["uri"] not in local_links:
                    yield local, link["from"], link["uri"], None
            else:
                yield local, link["from"], start + link["page"], position(page.rect.height, link)
    for local, box, target in refs(src, paper, cat):
        yield local, box, target, 0


def combine(cat, directory, outfile):
    dest = fitz.open()
    make_frontmatter(dest, cat)
    for paper in cat["papers"]:
        require(paper["start"] == len(dest) + 1, "Page offset")
        with fitz.open(pdf_path(paper, directory)) as src:
            dest.insert_pdf(src, links=False, annots=False)
    fill_frontmatter(dest, cat)
    toc = [[1, "Cover", 1], [1, "Reading guide", 2]]
    for j, title in enumerate(cat["parts"], 1):
        toc.append([1, f"Part {j}   ·   {title}", 2 + j])
        for paper in cat["papers"]:
            if paper["part"] != j:
                continue
            offset = paper["start"] - 1
            toc.append([2, paper["roman"] + "   " + paper["title"], offset + 1])
            with fitz.open(pdf_path(paper, directory)) as src:
                for local, box, target, y in links(src, paper, cat):
                    page = dest[offset + local]
                    if y is None:
                        page.insert_link({"kind": fitz.LINK_URI, "from": box, "uri": target})
                    else:
                        goto(page, box, target, y)
                for level, label, pg, action in src.get_toc(False):
                    toc.append([level + 2, label, offset + pg, position(HEIGHT, action)])
    dest.set_toc(toc, collapse=2)
    dest.set_metadata({"title": cat["title"], "subject": "Research papers I–XVII",
                       "keywords": "tensors, arithmetic complexity, graph width, approximation, Lean"})
    dest.save(outfile, garbage=4, deflate=True)
    dest.close()


def verify_volume(cat, directory, path):
    """Recompare every article page, destination and bibliography link after merging."""
    expected = FRONT + sum(paper["count"] for paper in cat["papers"])
    with fitz.open(path) as doc:
        require(len(doc) == expected and doc.metadata["title"] == cat["title"], "Volume identity")
        counts = Counter()
        outlines = doc.get_toc(False)
        for level, title, page, action in outlines:
            require(1 <= page <= expected and action["page"] == page - 1, "Outline " + title)
            if level >= 3:
                require(clean(title)[:24] in clean(doc[page - 1].get_text()), "Heading " + title)
        starts = {a["start"] for a in cat["papers"]}
        require(starts == {pg for lvl, _, pg, _ in outlines if lvl == 2}, "Volume bookmarks")
        require(starts == {l["page"] + 1 for i in range(2, FRONT)
                           for l in doc[i].get_links() if l["page"] >= FRONT}, "Contents links")
        for page in doc:
            for link in page.get_links():
                k = link["kind"]
                if k == fitz.LINK_GOTO:
                    require(0 <= link["page"] < expected and -1 <= link["to"].y < HEIGHT,
                            "Page link in volume")
                    counts["internal"] += 1
                else:
                    require(k == fitz.LINK_URI and link["uri"].startswith("https://"), "Bad URL")
                    counts["web"] += 1
        for a in cat["papers"]:
            offset = a["start"] - 1
            with fitz.open(pdf_path(a, directory)) as src:
                check = Counter()
                for page in src:
                    target = doc[offset + page.number]
                    require(page.get_text() == target.get_text(), "Text changed in " + a["slug"])
                    for ln in target.get_links():
                        if ln["kind"] == fitz.LINK_URI:
                            check[(page.number, ln["uri"], None)] += 1
                        else:
                            check[(page.number, ln["page"] + 1, round(ln["to"].y, 2))] += 1
                wanted = Counter((i, t, round(y, 2) if y is not None else None)
                                 for i, r, t, y in links(src, a, cat))
                require(not (check - wanted) and check == wanted,
                        f"{a['slug']} differ {check - wanted} and {wanted - check}")
        print(f"Collection of {len(doc)} pages, {len(outlines)} bookmarks, links {dict(counts)}")
