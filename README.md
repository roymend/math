# Mathematics

[Tensor geometry](tensor-geometry/) · [Complexity theory](complexity-theory/) · [Geometric topology](geometric-topology/) · [Lean proofs](lean/)

This repository contains 26 research manuscripts with PDFs and LaTeX sources. The 21 papers in tensor geometry and complexity theory have companion Lean 4 proofs. The five geometric topology manuscripts present mathematical proofs and algorithms for review.

## Tensor Geometry and Classical Complexity

**[Read the collected edition](collections/tensor-frontier/Tensor-Geometry-and-Classical-Complexity.pdf)** · [All 17 articles and sources](collections/tensor-frontier/) · [Match the papers to Lean](collections/tensor-frontier/CONCORDANCE.md) · [Verification record](lean/tensor-frontier/STATUS.md)

What does it cost for two tensor indices to agree? At a spectral point, the logarithmic value of sharing one bit behaves like a distance. The papers use that observation to study tensor rank, arithmetic lower bounds and approximation. Other arguments use graph width, symmetry and counting logic.

Three ways into the collection are the [exact formula for odd cycle complements](tensor-geometry/papers/02-odd-cycle-complements.pdf), the [clique lower bound with missing terms](complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf) and a [two-variable counterexample about subgraph counting](complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf). Roman numerals in the next two sections refer to this collected edition.

## Tensor geometry

The [tensor geometry guide](tensor-geometry/) brings together five papers. [*Adding a Euclidean sheet to a spectral space*](tensor-geometry/papers/Sheets.pdf) explains how to enlarge a spectral space while preserving the prices already realized there. Its [proof guide](lean/prime-bounds/PROOFS.md#adding-a-euclidean-sheet-to-a-spectral-space) follows the construction into two arithmetic lower bounds. Papers I–IV cover spectral distances, odd polygons, cones over graphs and the growth of tensor rank at odd orders.

## Complexity theory

The [complexity guide](complexity-theory/) groups 16 papers by the objects being computed.

| Subject | Papers | Questions |
| --- | --- | --- |
| [Algebraic complexity](complexity-theory/algebraic-complexity/) | Three linear algebra papers and V–VI | How hard is a single dense solve? What if a matrix factor is squared entrywise? How much of a clique polynomial can be discarded while keeping a lower bound? |
| [Graph polynomials and symmetry](complexity-theory/graph-polynomials/) | VII–XIII | When do graph widths characterize arithmetic size? How do the answers change for rectangular matrices and injective maps? |
| [Approximation on cubic graphs](complexity-theory/approximation/) | XIV–XVII | How can one graph encode a maximum cut, two geometric optima and four tensor exponents with the same value? |

## Geometric topology

**[Isotopy of connected surfaces in three-space and the three-sphere](geometric-topology/surface-isotopy/isotopy.pdf)** · [Reading guide](geometric-topology/surface-isotopy/) · [Algorithm](geometric-topology/surface-isotopy/source/chapter17.tex#L5) · [Main theorem](geometric-topology/surface-isotopy/source/chapter17.tex#L181)

**When are two embeddings of a surface isotopic?** The main manuscript proposes a decision algorithm for compact connected tame surfaces of arbitrary genus in $\mathbb{R}^3$ and $S^3$, given finite piecewise linear models. It covers closed surfaces and surfaces with boundary, including nonorientable ones. It treats both ambient and ordinary isotopy, whether we compare the images alone or prescribe where each point must go.

The closed case in three-space addresses [Problem 3.32 in the Kirby problem list](https://math.berkeley.edu/sites/default/files/surv-295-ruberman-watermarked-author-pdf.pdf#page=154). Cutting along the surface gives two pieces. Even when the corresponding pieces are homeomorphic, the maps on the two sides must [agree on the surface](geometric-topology/surface-isotopy/source/chapter00.tex#L79). Each side can allow infinitely many boundary maps up to isotopy. The proposed proof uses [relative Heegaard splittings](geometric-topology/surface-isotopy/source/chapter00.tex#L318) to decide whether a common map exists.

**Extensions.** [Four companion papers](geometric-topology/surface-links/) extend the algorithm to finite families of disjoint surfaces that may be linked or nested. They also give two direct decision procedures for special cases and a [complete group invariant](geometric-topology/surface-links/papers/04-marked-diagrams.pdf) for mixtures of closed and bordered surfaces. The [geometric topology guide](geometric-topology/) explains how the results fit together.

## Reading the formal proofs

The [Lean guide](lean/) identifies the project for each paper and links to build instructions, theorem statements and dependency records. The [collection concordance](collections/tensor-frontier/CONCORDANCE.md) maps 484 audited entries to specific passages in papers I–XVII. These include definitions and intermediate lemmas.

The manuscripts are AI-assisted research presented for review. Lean checks the statements under their stated hypotheses. The [document checks](collections/tensor-frontier/CHECKS.md) explain how the exposition was compared with the proofs. The [approximation guide](complexity-theory/approximation/#the-hardness-assumption) identifies the external Label Cover premise for the numerical hardness result.
