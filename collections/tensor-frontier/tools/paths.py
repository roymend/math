"""Locations shared by the collection, its subject guides and the Lean index."""
import os
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
REPO = ROOT.parents[1]
LEAN = REPO / "lean" / "tensor-frontier"
VOLUME = "Tensor-Geometry-and-Classical-Complexity.pdf"
GITHUB = "https://github.com/roymend/math/"
COLLECTION = GITHUB + "tree/main/collections/tensor-frontier"
CONCORDANCE = GITHUB + "blob/main/collections/tensor-frontier/CONCORDANCE.md"


def papers(number):
    """Return the subject folder containing the given article and its source."""
    for last, subject in [(4, "tensor-geometry"),
                          (6, "complexity-theory/algebraic-complexity"),
                          (13, "complexity-theory/graph-polynomials"),
                          (17, "complexity-theory/approximation")]:
        if 1 <= number <= last:
            return REPO / subject / "papers"
    raise ValueError(f"Unknown paper {number}")


def article(a, extension=".tex"):
    return papers(a["id"]) / (a["slug"] + extension)


def pdf_path(a, directory=None):
    """Use the temporary build if available, otherwise the checked-in file."""
    return (directory or papers(a["id"])) / (a["slug"] + ".pdf")


def relative(path):
    """Make a link from the Markdown or HTML index in this collection."""
    return Path(os.path.relpath(path, ROOT)).as_posix()


def github_pdf(a):
    return GITHUB + "blob/main/" + pdf_path(a).relative_to(REPO).as_posix()
