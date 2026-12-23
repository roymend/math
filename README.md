# Mathematics

[Tensor geometry](tensor-geometry/) · [Complexity theory](complexity-theory/) · [Geometric topology](geometric-topology/) · [Number theory](number-theory/) · [Lean proofs](lean/)

This repository contains 31 individual research manuscripts with PDFs and LaTeX sources. Four Lean 4 projects accompany 22 papers, including a conditional formalization in geometric topology. The other nine manuscripts cover binary 3-SAT, the isotopy of surfaces and surface links, shifted prime correlations and Dedekind zeta functions. The [collections](collections/) include unified papers on [solving linear systems](collections/dense-linear-solve/) and [the five surface isotopy results](collections/surface-isotopy/).

## Tensor Geometry and Classical Complexity

**[Read the collected edition](collections/tensor-frontier/Tensor-Geometry-and-Classical-Complexity.pdf)** · [All 17 articles and sources](collections/tensor-frontier/) · [Match the papers to Lean](collections/tensor-frontier/CONCORDANCE.md) · [Verification record](lean/tensor-frontier/STATUS.md)

What does it cost for two tensor indices to agree? At a spectral point, the logarithmic value of sharing one bit behaves like a distance. The papers use that observation to study tensor rank, arithmetic lower bounds and approximation. Other arguments use graph width, symmetry and counting logic.

Three ways into the collection are the [exact formula for odd cycle complements](tensor-geometry/papers/02-odd-cycle-complements.pdf), the [clique lower bound with missing terms](complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf) and a [two-variable counterexample about subgraph counting](complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf). Roman numerals in the next two sections refer to this collected edition.

## Tensor geometry

The [tensor geometry guide](tensor-geometry/) brings together five papers. [*Adding a Euclidean sheet to a spectral space*](tensor-geometry/papers/Sheets.pdf) explains how to enlarge a spectral space while preserving the prices already realized there. Its [proof guide](lean/prime-bounds/PROOFS.md#adding-a-euclidean-sheet-to-a-spectral-space) follows the construction into two arithmetic lower bounds. Papers I–IV cover spectral distances, odd polygons, cones over graphs and the growth of tensor rank at odd orders.

## Complexity theory

The [complexity guide](complexity-theory/) groups 17 papers by the objects being computed.

| Subject | Papers | Questions |
| --- | --- | --- |
| [Binary 3-SAT](complexity-theory/binary-3sat/) | [Research draft](complexity-theory/binary-3sat/papers/binary-3sat-lower-bound.pdf) | How much time or Boolean circuit size is needed to decide satisfiability when variable names are written in binary? |
| [Algebraic complexity](complexity-theory/algebraic-complexity/) | Three linear algebra papers and V–VI | How hard is a single dense solve? What if a matrix factor is squared entrywise? How much of a clique polynomial can be discarded while keeping a lower bound? |
| [Graph polynomials and symmetry](complexity-theory/graph-polynomials/) | VII–XIII | When do graph widths characterize arithmetic size? How do the answers change for rectangular matrices and injective maps? |
| [Approximation on cubic graphs](complexity-theory/approximation/) | XIV–XVII | How can one graph encode a maximum cut, two geometric optima and four tensor exponents with the same value? |

## Geometric topology

[Connected surfaces](geometric-topology/surface-isotopy/) · [Surface links](geometric-topology/surface-links/) · [Degree-one maps](geometric-topology/degree-one-maps/) · [Geometric topology guide](geometric-topology/)

### Isotopy of surfaces

**[Deciding isotopy of surfaces and surface links in three-space and the three-sphere](collections/surface-isotopy/surface-isotopy.pdf)** · [Guide to the five results](collections/surface-isotopy/) · [Introduction](collections/surface-isotopy/source/opening.tex) · [Connected decision algorithm](collections/surface-isotopy/source/chapter17.tex) · [Source ZIP](collections/surface-isotopy/surface-isotopy-source.zip)

**When are two embeddings of a surface isotopic?** The main manuscript proposes a decision algorithm for compact connected tame surfaces of arbitrary genus in $\mathbb{R}^3$ and $S^3$, given finite piecewise linear models. It covers closed surfaces and surfaces with boundary, including nonorientable ones. It treats both ambient and ordinary isotopy, whether we compare the images alone or prescribe where each point must go.

The closed case in three-space addresses [Problem 3.32 in the Kirby problem list](https://math.berkeley.edu/sites/default/files/surv-295-ruberman-watermarked-author-pdf.pdf#page=154). Cutting along the surface gives two pieces. Even when the corresponding pieces are homeomorphic, the maps on the two sides must [agree on the surface](geometric-topology/surface-isotopy/source/chapter00.tex#L79). Each side can allow infinitely many boundary maps up to isotopy. The proposed proof uses [relative Heegaard splittings](geometric-topology/surface-isotopy/source/chapter00.tex#L318) to decide whether a common map exists.

**Extensions.** [Four companion papers](geometric-topology/surface-links/) extend the algorithm to finite families of disjoint surfaces that may be linked or nested. They also give two direct decision procedures for special cases and a [complete group invariant](geometric-topology/surface-links/papers/04-marked-diagrams.pdf) for mixtures of closed and bordered surfaces.

### Degree-one maps and Heegaard genus

**[Degree-one maps that increase Heegaard genus](geometric-topology/degree-one-maps/degree-one.pdf)** · [Reading guide and source](geometric-topology/degree-one-maps/) · [Lean project](lean/kirby-3-33/) · [External hypotheses](lean/kirby-3-33/INPUTS.md)

Can a degree-one map between closed orientable three-manifolds increase Heegaard genus? The preprint proposes a counterexample to [Problem 3.33 in *K3*](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf#page=155) with source genus at most **11** and target genus **12**. The construction gives arbitrarily large increases for reducible targets. For a connected sum of many copies of a fixed manifold, the least possible source genus per copy tends to the rank of the summand’s fundamental group. The companion Lean proofs establish the repeated-sum results under explicit geometric and numerical hypotheses.

## Number theory

### Dedekind zeta functions

[Frobenius intersections and the extended Riemann hypothesis](number-theory/papers/weil-intersections-erh.pdf) ([Hexagon 2612.06634](https://hexagonmath.org/2612.06634)) adapts Weil’s argument on the square of a curve to a numerical intersection pairing. This research draft proposes a deduction of Dedekind ERH from Theorem 10.2 of OpenAI’s preprint on spectral heights. The [reading guide](number-theory/#frobenius-intersections-and-the-extended-riemann-hypothesis) links to the input, the dependency analysis, the LaTeX source and the finite checks. The argument awaits independent review.

### Shifted prime correlations

How much can divisor sums tell us about pairs of primes two units apart? Two [research drafts on shifted prime correlations](number-theory/#shifted-prime-correlations) approach this question independently.

- [A spectral estimate for shifted Möbius divisor correlations](number-theory/papers/divisor-correlation.pdf) proposes an estimate for larger divisors of $n$ and $n+2$. For equally sized divisors, the proposed range extends up to exponents strictly below $4/7$.
- [Unitary divisors and a reflection identity for shifted prime correlations](number-theory/papers/unitary-reflection.pdf) relates the prime-pair average to a signed average over pairs of composites. The sign of that average remains the central difficulty.

Both drafts await independent review. Neither proves the twin prime conjecture or improves the bound on prime gaps.

## Reading the formal proofs

The [Lean guide](lean/) identifies the papers covered by each project and links to build instructions, theorem statements and dependency records. The [collection concordance](collections/tensor-frontier/CONCORDANCE.md) maps 484 audited entries to specific passages in papers I–XVII. These include definitions and intermediate lemmas.

The manuscripts are AI-assisted research presented for review. Lean checks the statements under their stated hypotheses. The [document checks](collections/tensor-frontier/CHECKS.md) explain how the exposition was compared with the proofs. The [approximation guide](complexity-theory/approximation/#the-hardness-assumption) identifies the external Label Cover premise for the numerical hardness result.
