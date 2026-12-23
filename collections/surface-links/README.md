# Links of surfaces

For a single paper with the connected result first, a common introduction and one bibliography, see [Deciding isotopy of surfaces and surface links](../surface-isotopy/). This earlier edition retains the five original manuscripts and their numbering.

[Mathematics](../../) · [Geometric topology](../../geometric-topology/) · [Four standalone papers](../../geometric-topology/surface-links/) · [Proof guide and checks](../../geometric-topology/surface-links/CHECKS.md)

**[Read the collected edition (PDF, 313 pages)](Links-of-Surfaces.pdf)**

The collection brings four papers on linked and nested surfaces together with the earlier manuscript on connected surfaces. The general algorithm in Paper III uses a calculation inside that manuscript. Page 3 of this edition gives a linked route through the argument, with direct jumps to the splitting results.

## Contents

Page ranges count from the cover. Each work keeps its own printed numbers and references. In a PDF reader with navigation support, click a page number to return to the reading guide or the running header to return to the proof guide. The outline includes every chapter and section in the individual outlines.

| PDF pages | Labels | Work |
| --- | --- | --- |
| 1–3 | Guide | Cover, reading guide and proof guide |
| 4–15 | I | [Prescribed maps of surface links](../../geometric-topology/surface-links/papers/01-prescribed-maps.pdf) |
| 16–29 | II | [Torus equations for surface links](../../geometric-topology/surface-links/papers/02-torus-equations.pdf) |
| 30–47 | III | [Simultaneous isotopy of surface links](../../geometric-topology/surface-links/papers/03-simultaneous-isotopy.pdf) |
| 48–60 | IV | [A complete group invariant for surface links](../../geometric-topology/surface-links/papers/04-marked-diagrams.pdf) |
| 61–313 | MS | [Isotopy of connected surfaces in three-space and the three-sphere](../../geometric-topology/surface-isotopy/isotopy.pdf) |

For the explicit three-band example, go to page 32. The general algorithm is on page 43. The invariant is defined on pages 50–51 and its completeness is proved on page 57. The relative splitting assertion in MS is on page 83 of the collection.

These are research manuscripts for review. The procedures in I and II and the classification in IV have proofs independent of the relative splitting calculation in MS.

## Rebuild the edition

The builder uses the published PDFs in [surface-links/papers](../../geometric-topology/surface-links/papers/) and [surface-isotopy](../../geometric-topology/surface-isotopy/). To regenerate those inputs first, see the [instructions for I–IV](../../geometric-topology/surface-links/#rebuilding) and [instructions for MS](../../geometric-topology/surface-isotopy/#building-the-pdf). The [guide](guide.tex) contains page references into the individual works. Check them if the pagination changes.

From this directory, with [Tectonic](https://tectonic-typesetting.github.io/) on the path and Python 3.10 or newer, run

```sh
python -m pip install PyMuPDF==1.25.3
python volume.py --output rebuilt.pdf
```

[volume.py](volume.py) typesets the guide in a temporary directory using the [shared layout](../../geometric-topology/surface-links/source/layout.tex) and [cover drawing](cover.pdf). It converts links between the five manuscripts to jumps within the volume. It checks the printed text and rendering of every page against the corresponding input, then checks bookmarks and link destinations. Without the output option the script writes [Links-of-Surfaces.pdf](Links-of-Surfaces.pdf) after validation.

The cover is a diagram of three bands with cyclic crossing choices. To regenerate its vector drawing, run `python cover.py` with [ReportLab](https://pypi.org/project/reportlab/) installed.
