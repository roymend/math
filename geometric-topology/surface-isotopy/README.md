# Isotopy of connected surfaces in three-space and the three-sphere

*Boundary maps and relative Heegaard splittings* · December 2026

**[Read the manuscript (PDF, 243 pages)](isotopy.pdf)** · [LaTeX source](source/) · [References](source/references.tex)

This manuscript proposes a solution to the connected case of Problem 3.32, posed by Marc Lackenby in [*K3: A New Problem List in Low-Dimensional Topology*](https://doi.org/10.1090/surv/295). The proposed proof is open for review. The paper gives mathematical algorithms and pseudocode. This directory contains no software implementation or Lean formalization.

## The question

Take the boundary of a thin tube around a trefoil knot in the three-sphere. Delete a point inside the tube to obtain a torus in three-space. Then repeat the construction with a point outside the tube. In one case the bounded region is a solid torus. In the other it has nonabelian fundamental group. The two tori cannot be ambient isotopic in three-space, although filling in the deleted point gives the same surface in the three-sphere.

The algorithm takes two connected closed tame surfaces of any genus, given by finite piecewise linear models. In three-space it keeps track of the side containing infinity. It handles both unparametrized images and embeddings with a prescribed identification. In either case the maps on the two sides must agree on the common boundary.

## Reading guide

For the algorithm itself, start with **[Chapter 17](source/chapter17.tex)**. Sections 17.1–17.3 give the procedure and termination argument. Theorem 17.1 states the result on page 231 of the printed text (PDF page 238).

| Topic | Where to look |
| --- | --- |
| Ordinary and ambient isotopy | [§0.2, Lemma 0.2](source/chapter00.tex). Craggs’s theorem gives the same endpoint classification even if intermediate embeddings are wild. The ambient motion may follow a different path. |
| The algebraic invariant | [§§0.4–0.5](source/chapter00.tex). The diagram of Bellettini, Paolini and Wang records the two inclusion homomorphisms on fundamental groups and the surface intersection form. The equivalence algorithm assumes both input diagrams are realizable by such surfaces. |
| The main new claim | [§0.6](source/chapter00.tex). The relative splitting assertion asks for an effective list of splitting classes with a genus bound, up to homeomorphisms fixing the entire boundary, and a way to locate a given splitting in that list. |
| Reduction to that claim | [Chapter 1](source/chapter01.tex) and [Chapter 2](source/chapter02.tex) set up and solve the boundary equations using the relative splitting assertion. |
| Proof of the splitting assertion | Chapters 3–7 develop the moves and induction. Chapters 8–12 treat hyperbolic blocks and Chapters 13–16 use annuli. The two finite graph constructions culminate in [Chapter 12](source/chapter12.tex) and [Chapter 16](source/chapter16.tex). |

## Building the PDF

From the repository root, run

```sh
cd geometric-topology/surface-isotopy/source
tectonic --untrusted isotopy.tex
```

The checked build used [Tectonic](https://tectonic-typesetting.github.io/) 0.17.0. The first run may download TeX packages. The output is `source/isotopy.pdf` within this project, separate from the published PDF.

[isotopy.tex](source/isotopy.tex) sets the style and includes each chapter, the [notation guide](source/notation.tex) and the bibliography. All eight [vector figures](source/figures/) are included. To regenerate them, run `python draw.py` in the source directory with [ReportLab](https://pypi.org/project/reportlab/) installed.

The argument and manuscript were developed with OpenAI Codex.
