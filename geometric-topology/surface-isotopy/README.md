# Isotopy of connected surfaces in three-space and the three-sphere

*Boundary maps and relative Heegaard splittings* · December 2026

For the full argument and all four extensions, see the [unified paper](../../collections/surface-isotopy/). Its Theorem A is the connected result. Page numbers below refer to the standalone manuscript.

[Mathematics](../../) · [Geometric topology](../) · **[Read the manuscript (PDF, 253 pages)](isotopy.pdf)** · [LaTeX source](source/) · [References](source/references.tex)

When do two embeddings of a surface differ by a motion of the surrounding space? What changes if only the surface has to move through embeddings? The manuscript proposes a uniform decision procedure for both questions, given finite piecewise linear models of **compact connected tame surfaces**. Genus and the number of boundary circles are unrestricted.

The proposed proof is open for review. The closed case in three-space addresses the connected case of Problem 3.32, recorded by Marc Lackenby in [*K3: A New Problem List in Low-Dimensional Topology*](https://doi.org/10.1090/surv/295). The paper gives mathematical algorithms and pseudocode. The repository has no full implementation or Lean formalization of this result.

## Links of surfaces

The [four companion papers](../surface-links/) treat finite unions of disjoint surfaces, with arbitrary linking and nesting. The [collected edition](../../collections/surface-links/Links-of-Surfaces.pdf) includes this manuscript in full. It is called MS there.

[Paper III](../surface-links/papers/03-simultaneous-isotopy.pdf) uses the [configuration problem of §2.1](source/chapter02.tex#L5), where several unknowns and several pieces are already allowed. The proof of [Theorem 17.1](source/chapter17.tex#L181) obtains the required boundary calculation before specializing to connected inputs. The [proof guide](../surface-links/CHECKS.md) traces that use. [Paper IV](../surface-links/papers/04-marked-diagrams.pdf) gives an algebraic description of the permitted changes of marking for a bordered surface and extends the invariant to arbitrary mixtures of components.

## Versions of the problem

Every row admits both **ordinary isotopy** through embeddings and **ambient isotopy** by homeomorphisms of the ambient space. Each can compare unparametrized images or require a prescribed point correspondence at the end. The boundary may move during the isotopy. The relative problem of fixing a boundary link pointwise throughout is outside the claim.

| Surface | Ambient space | Test after cutting |
| --- | --- | --- |
| Closed | $S^3$ | Try both matchings of the two pieces and require one common surface map. |
| Closed | $\mathbb{R}^3$ | Require the common map to match the pieces containing infinity. |
| With boundary | $S^3$ | Test the lift of one surface map on the entire boundary of the single cut piece. |
| With boundary | $\mathbb{R}^3$ | Use the same test. The complement is connected, so infinity adds no restriction. |

Surfaces with boundary may be orientable or nonorientable. An annulus and a Möbius band both give a torus as the boundary of the cut piece. The annulus gives two seams on that torus and the Möbius band gives one. The [worked examples](source/chapter00.tex#L286) explain which information the algorithm retains and why adding an unrestricted twist at a seam can give the wrong answer.

## Reading guide

For the procedure, start with **[§17.1](source/chapter17.tex#L5)** on PDF page 242. It branches into [Closed](source/chapter17.tex#L25) and [WithBoundary](source/chapter17.tex#L45). [Theorem 17.1](source/chapter17.tex#L181) states all four endpoint questions on printed page 240 (PDF page 247).

| Topic | Where to look |
| --- | --- |
| Endpoints | [§0.2](source/chapter00.tex#L47) handles infinity and uses Craggs’s theorem to show that ordinary and ambient isotopy have the same possible endpoints, even with wild intermediate embeddings. The ambient motion may follow a different path. |
| Closed surfaces | [§0.3](source/chapter00.tex#L71) derives the common-map criterion for two complementary pieces. |
| Surfaces with boundary | [§0.4](source/chapter00.tex#L102) constructs the cut and proves the lift criterion. [§0.5](source/chapter00.tex#L138) realizes the lift using a product or twisted interval bundle and prescribes the seam annuli. |
| Prescribed correspondence | [Corollary 0.4](source/chapter00.tex#L96) and [Proposition 0.6](source/chapter00.tex#L130) use direct extension tests, independent of the relative splitting assertion. |
| Free correspondence | [Chapters 1](source/chapter01.tex) and [2](source/chapter02.tex) solve the resulting boundary equations using the [relative splitting assertion](source/chapter00.tex#L318). This is the main new claim to check. |
| Relative splittings | Chapters 3–7 develop the moves and induction. The two finite graph constructions culminate in [Chapter 12](source/chapter12.tex) for hyperbolic blocks and [Chapter 16](source/chapter16.tex) for annular tests. |
| Termination and correctness | [§17.3](source/chapter17.tex#L155) gives the termination arguments. [§17.4](source/chapter17.tex#L179) assembles the proof for both types of cut and both ambient spaces. |

## Invariants

For a closed surface, the [diagram of Bellettini, Paolini and Wang](source/chapter00.tex#L191) records the two inclusion homomorphisms on fundamental groups and the surface intersection form. For nonempty boundary, the manuscript gives a [marked inclusion](source/chapter00.tex#L225) from the group of the cut boundary into the group of the cut manifold. Changes of marking must come from lifts of surface homeomorphisms. In both settings the [algebraic decision procedure](source/chapter17.tex#L213) assumes the input data are realizable.

## Building the PDF

From the repository root, run

```sh
cd geometric-topology/surface-isotopy/source
tectonic --untrusted isotopy.tex
```

The checked build used [Tectonic](https://tectonic-typesetting.github.io/) 0.17.0. The first run may download TeX packages. The output is `source/isotopy.pdf` within this project, separate from the published PDF.

[isotopy.tex](source/isotopy.tex) sets the style and includes each chapter, the [notation guide](source/notation.tex) and the bibliography. All nine [vector figures](source/figures/) are included. To regenerate them, run `python draw.py` in the source directory with [ReportLab](https://pypi.org/project/reportlab/) installed.

The argument and manuscript were developed with OpenAI Codex.
