"""Check the declaration index, manuscript locators and bibliographies.

The checks here detect changes in files and missing references. Judging whether
a proof in prose corresponds to a formal proof still requires mathematical work.
"""
from __future__ import annotations

from collections import Counter
from hashlib import sha256
import json
import re

from paths import COLLECTION, CONCORDANCE, LEAN, TOOLS, article, github_pdf, pdf_path

MANIFEST = "614c1294c3c6289fcb037e26f918c8bc19e07c176f167783948c4c57b7ea4c49"


def read(path):
    return path.read_text(encoding="utf-8")


def require(value, msg):
    if not value:
        raise ValueError(msg)


def fingerprint(path):
    return sha256(path.read_bytes()).hexdigest()


def lean_index():
    manifest = LEAN / "SOURCE.sha256"
    require(fingerprint(manifest) == MANIFEST, "Proof bundle manifest changed")
    for row in read(manifest).splitlines():
        h, path = row.split("  ")
        require(fingerprint(LEAN / path) == h, "Source mismatch in " + path)
    index = read(LEAN / "docs" / "THEOREMS.md")
    pattern = (r'<a id="(theorem-[^"]+)"></a>\n+### \[`([^`]+)`\]\(\.\./([^)]+)#L(\d+)\)'
               r'\n+```lean\n(.*?)\n```')
    table = {}
    for anchor, name, src, line, ty in re.findall(pattern, index, re.S):
        line = int(line)
        excerpt = "\n".join(read(LEAN / src).splitlines()[line - 1:line + 15])
        excerpt = re.sub(r'/--.*?-/', ' ', excerpt, flags=re.S).strip()
        head = excerpt.splitlines()[0]
        require(name.split(".")[-1] in head, f"Check source of {name} near {head}")
        require(name not in table and ty, "Invalid or repeated declaration " + name)
        table[name] = dict(name=name, anchor=anchor, file=src, line=line, type=ty)
    require(len(table) == 484, "Unexpected size of the audit")
    return table


def load_catalog():
    cat = json.loads(read(TOOLS / "catalog.json"))
    rows = lean_index()
    papers = cat["papers"]
    require([a["id"] for a in papers] == list(range(1, 18)), "Check paper order")
    used = Counter(n for a in papers for g in a["groups"] for n in g["entries"])
    require(used == Counter(rows.keys()),
            f"Unassigned {rows.keys() - used.keys()}, extra {used - Counter(rows.keys())}")
    expected = {article(a) for a in papers}
    directories = {p.parent for p in expected}
    require({p for d in directories for p in d.glob("[0-9][0-9]-*.tex")} == expected,
            "Unexpected set of numbered manuscripts")
    for paper in papers:
        for g in paper["groups"]:
            g["items"] = [rows[n] for n in g.pop("entries")]
    return cat


RESULT = re.compile(
    r'\\begin\{(theorem|lemma|proposition|corollary|remark|definition|example)\}'
    r'(?:\[.*?\])?\s*\\label\{([^}]+)\}', re.S)
CITE = re.compile(r'\\cite(?:\[([^\]]*)\])?\{([^}]+)\}')
AUX = re.compile(r'^\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}\{.*?\}\{([^}]+)\}', re.M)
SECTION = re.compile(r'\\numberline\s*\{([0-9A-Z.]+)\}')
BIB = re.compile(r'\\bibitem\{([^}]+)\}\s*(.+?)(?=\n\n|\n\\end\{thebibliography\})', re.S)
HREF = re.compile(r'\\href\{([^}]+)\}')


def page_map(cat, directory):
    """Extract only the numbering metadata, omitting TeX logs and paths."""
    data = {}
    for a in cat["papers"]:
        slug = a["slug"]
        aux = read(directory / (slug + ".aux"))
        data[slug] = dict(labels=AUX.findall(aux), sections=SECTION.findall(aux),
                          tex=fingerprint(article(a)),
                          pdf=fingerprint(pdf_path(a, directory)))
    return data


def locations(text, aux, paper):
    ident = paper["slug"]
    types = {lab: t.title() for t, lab in RESULT.findall(text)}
    labels = {}
    locs = {}
    for label, n, page, dest in aux["labels"]:
        tag = dest.partition(".")[0]
        kind = types.get(label, {"equation": "Equation", "section": "Section",
                               "subsection": "Section", "appendix": "Appendix"}.get(tag))
        require(kind and label not in labels, f"{ident} check label {label} ({dest})")
        mark = "\\label{" + label + "}"
        require(text.count(mark) == 1, f"{ident} inconsistent label {label}")
        loc = f"{kind} {n}"
        locs[loc] = dest
        line = text[:text.index(mark)].count("\n") + 1
        labels[label] = dict(number=n, location=loc, page=int(page), line=line, dest=dest)
    paper["anchors"] = labels
    for n in aux["sections"]:
        if n.isalpha():
            continue
        locs.setdefault("Section " + n, ("subsection." if "." in n else "section.") + n)
    require(set(re.findall(r'\\label\{([^}]+)\}', text)) == set(labels),
            ident + " label inventory differs from TeX output")
    for key in re.findall(r'\\(?:eq)?ref\{([^}]+)\}', text):
        require(key in labels, ident + " broken reference " + key)
    for group in paper["groups"]:
        group.update(labels[group["label"]])
    paper["groups"].sort(key=lambda g: g["line"])
    paper["named"] = locs


def targets(locator):
    """Expand the section and theorem ranges used in inter-paper citations."""
    if not locator:
        return []
    loc = re.sub(r'\s+', ' ', locator.replace("~", " ")).strip()
    loc = re.sub(r'(?:\\S)+\s*', 'Section ', loc)
    loc = loc.replace("Lemmas", "Lemma").replace(", part 1", "")
    ans = []
    for bit in loc.split(" and "):
        m = re.fullmatch(r'([A-Za-z]+) ([0-9.]+)(?:--([0-9.]+))?', bit)
        require(m, "Unrecognized locator " + locator)
        tag, start, stop = m.groups()
        ans.append(f"{tag} {start}")
        if stop:
            ans.append(f"{tag} {stop}")
    return ans


def annotate(cat, directory, mapping=None):
    if mapping is None:
        mapping = page_map(cat, directory)
    papers = cat["papers"]
    others = {"P" + str(a["id"]): a for a in papers}
    for a in papers:
        name = a["slug"]
        src = read(article(a))
        aux = mapping[name]
        require(aux["tex"] == fingerprint(article(a)), name + " TeX changed")
        require(aux["pdf"] == fingerprint(pdf_path(a, directory)), name + " PDF changed")
        require("pdftitle={" + a["title"] + "}" in src, "Wrong title in " + name)
        locations(src, aux, a)
    public = {}
    counts = Counter()
    for a in papers:
        slug = a["slug"]
        src = read(article(a))
        refs = dict(BIB.findall(src))
        uses = CITE.findall(src)
        keys = [k.strip() for _, row in uses for k in row.split(",")]
        require(set(keys) == set(refs) and len(refs) == src.count("\\bibitem{"),
                f"{slug} check bibliography {set(refs) ^ set(keys)}")
        require(not re.search(r'(?:\b[A-Za-z]:[\\/](?i:users|windows|workspace|tmp)[\\/]|file://|/Users/|/home/|\\\\localhost|'
                              r'\\(?:input|include|includegraphics|bibliography|url)\{)', src),
                "Nonportable source " + slug)
        require(all(x.startswith("https://") for x in HREF.findall(src)), slug + " link")
        a["links"] = {}
        a["urls"] = [x.replace("\\#", "#").replace("\\_", "_") for x in HREF.findall(src)]
        require(COLLECTION in a["urls"] and
                f'{CONCORDANCE}#paper-{a["id"]}' in a["urls"], "Check guide links in " + slug)
        for key in keys:
            if key not in others:
                require(public.setdefault(key, refs[key]) == refs[key],
                        "Bibliography mismatch " + key)
                require(HREF.search(refs[key]), "Missing public URL " + key)
                continue
            other = others[key]
            require(other["id"] != a["id"] and other["title"] in refs[key] and
                    "paper " + other["roman"] + "," in refs[key], slug + " reference " + key)
            require(HREF.findall(refs[key]) == [github_pdf(other)], slug + " target " + key)
            a["links"][key] = other["id"]
        for loc, keys in uses:
            for key in keys.split(","):
                key = key.strip()
                if key in others:
                    counts["internal"] += 1
                    for item in targets(loc):
                        require(item in others[key]["named"], f"{slug} {key} missing {item}")
                        counts["locators"] += 1
                else:
                    counts["external"] += 1
    counts["works"] = len(public)
    print("Citation checks", dict(counts))
    return cat
