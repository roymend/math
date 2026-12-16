# Mathematics

[Tensor geometry](tensor-geometry/) · [Complexity theory](complexity-theory/) · [Geometric topology](geometric-topology/surface-isotopy/) · [Lean proofs](lean/)

This repository contains 22 research manuscripts with PDFs and LaTeX sources. The 21 papers in tensor geometry and complexity theory have companion Lean 4 proofs. The topology manuscript proposes a decision procedure and is open for review.

## Tensor Geometry and Classical Complexity

**[Read the collected edition](collections/tensor-frontier/Tensor-Geometry-and-Classical-Complexity.pdf)** · [All 17 articles and sources](collections/tensor-frontier/) · [Match the papers to Lean](collections/tensor-frontier/CONCORDANCE.md) · [Verification record](lean/tensor-frontier/STATUS.md)

What does it cost for two tensor indices to agree? At a spectral point, the logarithmic value of sharing one bit behaves like a distance. The papers use that observation to study tensor rank, arithmetic lower bounds and approximation. Other arguments use graph width, symmetry and counting logic.

Three ways into the collection are the [exact formula for odd cycle complements](tensor-geometry/papers/02-odd-cycle-complements.pdf), the [clique lower bound with missing terms](complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf) and a [two-variable counterexample about subgraph counting](complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf). The Roman numerals below refer to the collected edition.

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

**[Isotopy of connected surfaces in three-space and the three-sphere](geometric-topology/surface-isotopy/isotopy.pdf)** · [Reading guide](geometric-topology/surface-isotopy/) · [LaTeX source](geometric-topology/surface-isotopy/source/) · [Decision algorithm](geometric-topology/surface-isotopy/source/chapter17.tex)

When can one embedded surface be moved onto another? The manuscript treats ordinary and ambient isotopy of compact connected tame surfaces in $\mathbb{R}^3$ and $S^3$, including surfaces with boundary and nonorientable surfaces. It considers both images and parametrized embeddings given finite piecewise linear models.

## Reading the formal proofs

The [Lean guide](lean/) identifies the project for each paper and links to build instructions, theorem statements and dependency records. The [collection concordance](collections/tensor-frontier/CONCORDANCE.md) maps 484 audited entries to specific passages in papers I–XVII. These include definitions and intermediate lemmas.

The manuscripts are AI-assisted research presented for review. Lean checks the statements under their stated hypotheses. The [document checks](collections/tensor-frontier/CHECKS.md) explain how the exposition was compared with the proofs. The [approximation guide](complexity-theory/approximation/#the-hardness-assumption) identifies the external Label Cover premise for the numerical hardness result.
