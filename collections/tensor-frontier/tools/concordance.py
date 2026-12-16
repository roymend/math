"""Generate both the GitHub concordance and the offline statement reader."""
from html import escape as e
from indexing import read, require
from paths import LEAN, ROOT, TOOLS, VOLUME, article, pdf_path, relative


def render(cat):
    title = cat["title"]
    md = ["# Concordance of the papers and formal results", "",
          f"[Collected papers]({VOLUME}) · [Overview](README.md) · "
          f"[All Lean types]({relative(LEAN)}/docs/THEOREMS.md) · "
          f"[Verification record]({relative(LEAN)}/STATUS.md)", "",
          "Each of the 484 audited entries appears once below. "
          "A group points to the part of an argument where those entries are used or proved. "
          "Some entries are definitions, intermediate steps, or variants under different hypotheses. "
          "A single paper theorem often combines several of them. "
          "The notes explain the translation between the two presentations. "
          "Each name omits the common `TensorFrontier.` prefix.", "",
          "Click an entry for the printed Lean type, or follow the source link directly. "
          "The article page numbers restart at 1. "
          "For an offline search of names, proof notes and types, open `proof-index.html` in a browser.", "",
          "| Paper | Main topic | Audited entries |", "| :--- | :--- | ---: |"]
    html, opts = [], []
    for a in cat["papers"]:
        r, name, j = a["roman"], a["title"], a["id"]
        count = sum(len(g["items"]) for g in a["groups"])
        md.append(f'| [{r}](#paper-{j}) | {name} | {count} |')
        opts.append(f'<option value="{j}">{r} · {e(name)}</option>')
    for a in cat["papers"]:
        r, name, j = a["roman"], a["title"], a["id"]
        pdf, tex = relative(pdf_path(a)), relative(article(a))
        md.extend(["", f'<a id="paper-{j}"></a>', "", f"## {r} · {name}", "",
                   f"[Article]({pdf}) · [LaTeX]({tex}) · [Index](#concordance-of-the-papers-and-formal-results)"])
        html.append(f'<article data-paper="{j}"><h2><span>{r}</span> <a href="{pdf}">'
                    f'{e(name)}</a></h2><p class="intro">{e(a["summary"])}</p>')
        for index, g in enumerate(a["groups"], 1):
            paper_page, paper_line = g["page"], g["line"]
            loc, note = g["location"], g["explanation"]
            view = f"{pdf}#page={paper_page}"
            combined = f'{VOLUME}#page={a["start"] + paper_page - 1}'
            row = f"{tex}#L{paper_line}"
            md.extend(["", f"### {r}.{index} · {loc}", "",
                       f"[Page {paper_page}]({view}) · [LaTeX]({row})", "", note, ""])
            html.append(f'<section><header><h3>{e(loc)}</h3><div class="links">'
                        f'<a href="{view}">Article p. {paper_page}</a>'
                        f'<a href="{combined}">Volume</a><a href="{row}">LaTeX</a>'
                        f'</div></header><p>{e(note)}</p>')
            for item in g["items"]:
                stem, line, anchor = item["file"], item["line"], item["anchor"]
                short = stem.split("/")[-1]
                src = f"{relative(LEAN)}/{stem}#L{line}"
                decl = f"{relative(LEAN)}/docs/THEOREMS.md#{anchor}"
                n, ty = item["name"], item["type"]
                md.append(f"- [`{n}`]({decl}) · [{short}, line {line}]({src})")
                html.append(f'<details id="{anchor}"><summary><code>{e(n)}</code></summary>'
                            f'<div class="declaration"><div class="links">'
                            f'<a href="{src}">{e(short)} · line {line}</a>'
                            f'<a href="{decl}">Type index</a>'
                            f'<a href="#{anchor}">Permalink</a></div>'
                            f'<pre><code>{e(ty)}</code></pre></div></details>')
            html.append("</section>")
        html.append('</article>')
    template = read(TOOLS / "reader-template.html")
    result = template.replace("@TITLE@", e(title)).replace("@OPTIONS@", "\n".join(opts))
    result = result.replace("@VOLUME@", VOLUME).replace("@LEAN@", relative(LEAN))
    result = result.replace("@PROOFS@", "\n".join(html))
    require(result.count('<details id="theorem-') == 484, "Incomplete HTML")
    return {"CONCORDANCE.md": "\n".join(md) + "\n", "proof-index.html": result}


def build(cat, check=False):
    for filename, body in render(cat).items():
        path = ROOT / filename
        if check:
            require(body == read(path), "Concordance mismatch in " + filename)
        else:
            path.write_text(body, encoding="utf-8", newline="\n")
