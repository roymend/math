# Tensor Geometry and Classical Complexity

[Mathematics](../../) · [Tensor geometry](../../tensor-geometry/) · [Complexity theory](../../complexity-theory/) · [Lean project](../../lean/tensor-frontier/)

[**Read the collected papers (133 pages)**](Tensor-Geometry-and-Classical-Complexity.pdf) · [Match the papers to Lean](CONCORDANCE.md) · [Verification record](../../lean/tensor-frontier/STATUS.md) · [Reproduce the checks](CHECKS.md)

This collection pairs 17 AI-assisted research manuscripts with their Lean 4 proofs. Each paper has its own numbering, bibliography and self-contained LaTeX source. The collected edition adds a reading guide, a linked contents page for each part, and links between papers. Its running headers return to the contents. In the standalone PDFs, the collection title opens this guide, the Roman numeral opens the corresponding section of the concordance and each companion title in the bibliography opens that paper.

## Where to start

- **For a short example**, read [XI](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf). A pattern consisting of complete rows and empty rows has a large vertex cover even after complementation. Its polynomial can still be evaluated from the multiset of row histograms.
- **For tensor geometry**, start with [I](../../tensor-geometry/papers/01-spectral-prices.pdf). A wire requires its two endpoint indices to agree. At a spectral point its logarithmic value is a distance. Papers II and IV use restrictions on those distances. Paper III builds distance tables in a cone and asks what the geometric relaxation alone can prove.
- **For clique lower bounds**, read [VI](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf). Section 2 gives a short path to the arithmetic class separations. Sections 3–8 give a quantitative bound allowing missing monomials. Papers I and V explain how the lower bounds tolerate changes in coefficients. The results concern formal polynomials. Boolean clique detection remains a separate problem.
- **For approximation**, [XIV](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf) proves an exact identity without a hardness premise. Read [XVII](../../complexity-theory/approximation/papers/17-projection-games.pdf) for the external starting assumption, then [XVI](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf) for the cut construction and [XV](../../complexity-theory/approximation/papers/15-gap-reductions.pdf) for the promises, encodings and separate transfers from cut gaps.

## Papers

### Tensor geometry

The [subject guide](../../tensor-geometry/) also covers [*Adding a Euclidean sheet to a spectral space*](../../tensor-geometry/papers/Sheets.pdf), a separate paper with two applications to linear algebra.

| Paper | Article | Source | Formal entries |
| --- | --- | --- | ---: |
| I | [Spectral prices for wires, stars and shared labels](../../tensor-geometry/papers/01-spectral-prices.pdf) | [TeX](../../tensor-geometry/papers/01-spectral-prices.tex) | [14](CONCORDANCE.md#paper-1) |
| II | [A polygon inequality and the rank of odd cycle complements](../../tensor-geometry/papers/02-odd-cycle-complements.pdf) | [TeX](../../tensor-geometry/papers/02-odd-cycle-complements.tex) | [18](CONCORDANCE.md#paper-2) |
| III | [A cone obstruction to the semidefinite bound for graph prices](../../tensor-geometry/papers/03-expander-prices.pdf) | [TeX](../../tensor-geometry/papers/03-expander-prices.tex) | [16](CONCORDANCE.md#paper-3) |
| IV | [The excess in odd-order asymptotic tensor rank](../../tensor-geometry/papers/04-odd-order-tensors.pdf) | [TeX](../../tensor-geometry/papers/04-odd-order-tensors.tex) | [12](CONCORDANCE.md#paper-4) |

### Arithmetic complexity and symmetry

See the guides to [algebraic complexity](../../complexity-theory/algebraic-complexity/) and [graph polynomials](../../complexity-theory/graph-polynomials/) for the computational models and hypotheses.

| Paper | Article | Source | Formal entries |
| --- | --- | --- | ---: |
| V | [Weighted state sums and coefficient limits in three arithmetic models](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.pdf) | [TeX](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.tex) | [7](CONCORDANCE.md#paper-5) |
| VI | [Arithmetic lower bounds for clique polynomials with missing terms](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf) | [TeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex) | [58](CONCORDANCE.md#paper-6) |
| VII | [Short graph witnesses for arithmetic width](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf) | [TeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex) | [19](CONCORDANCE.md#paper-7) |
| VIII | [Width and cancellation in homomorphism polynomials](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf) | [TeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex) | [41](CONCORDANCE.md#paper-8) |
| IX | [Gate orbits, rigid circuits and width on square matrices](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf) | [TeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex) | [40](CONCORDANCE.md#paper-9) |
| X | [When gate orbits characterize treewidth on rectangular matrices](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf) | [TeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex) | [21](CONCORDANCE.md#paper-10) |
| XI | [A two-variable counterexample to the logical vertex cover conjecture](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf) | [TeX](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.tex) | [15](CONCORDANCE.md#paper-11) |
| XII | [Matching number and injective polynomials with unused positions](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf) | [TeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex) | [32](CONCORDANCE.md#paper-12) |
| XIII | [Deleting rows and columns in full-size subgraph polynomials](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf) | [TeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex) | [18](CONCORDANCE.md#paper-13) |

### Cubic graphs and approximation

The [approximation guide](../../complexity-theory/approximation/) follows the reductions from projection games to graph tensors and separates the exact identities from the hardness premise.

| Paper | Article | Source | Formal entries |
| --- | --- | --- | ---: |
| XIV | [Cubic graph tensors with seven equal objectives](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf) | [TeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex) | [43](CONCORDANCE.md#paper-14) |
| XV | [Transferring cut gaps to succinct graph tensor problems](../../complexity-theory/approximation/papers/15-gap-reductions.pdf) | [TeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex) | [64](CONCORDANCE.md#paper-15) |
| XVI | [From four-bit parity to sharp cut values on cubic networks](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf) | [TeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex) | [24](CONCORDANCE.md#paper-16) |
| XVII | [From bounded-degree projection games to cubic graph tensors](../../complexity-theory/approximation/papers/17-projection-games.pdf) | [TeX](../../complexity-theory/approximation/papers/17-projection-games.tex) | [42](CONCORDANCE.md#paper-17) |

## Following a proof

The [concordance](CONCORDANCE.md) assigns all 484 audited entries to passages in the articles. Each group gives a page, a source location and notes on how the argument uses the entries. A single theorem can have several formal versions. The count includes intermediate lemmas and definitions.

After cloning or extracting the whole repository, open [proof-index.html](proof-index.html) in a browser to search and expand the Lean statements offline. For example, searching for `robust_clique` finds the quantitative theorem in paper VI. On GitHub, the Markdown concordance provides direct links to the [type index](../../lean/tensor-frontier/docs/THEOREMS.md) and source lines. The [dependency index](../../lean/tensor-frontier/docs/DEPENDENCIES.md) records the additional formal libraries used in these proofs.

## Scope of verification

The [Lean record](../../lean/tensor-frontier/STATUS.md) documents the successful full build and axiom checks. The additional fresh kernel replay passed for the core library. The full-library replay was interrupted. This edition uses the same formal sources. The [paper checks](CHECKS.md) cover correspondence, references, finite calculations and document integrity. Lean checks formal statements with their hypotheses. Evaluating the exposition, the correspondence to published questions and the priority of results requires mathematical review.

The main numerical hardness theorem assumes bounded-degree Label Cover in the specified word model, with perfect completeness and soundness $1/250000$. The source is [Cohen-Addad, Karthik C. S. and Lee, full version, Definition A.7 and the first assertion of Theorem A.8, p. 48](https://arxiv.org/pdf/2111.10912v1#page=48). [Paper XVII](../../complexity-theory/approximation/papers/17-projection-games.pdf) and the [formal proof guide](../../lean/tensor-frontier/docs/PARITY.md) state exactly where the external input enters. The graph describes a tensor of growing order. The relative error for ordinary rank concerns the base-two logarithm of asymptotic rank.

## Sources and reuse

The manuscripts cite companion papers by title and number and public work by bibliographic reference. See [references and version details](../../lean/tensor-frontier/REFERENCES.md) and [third-party notices](../../lean/tensor-frontier/THIRD_PARTY.md) for the formal development. This review edition carries no named byline and specifies no new license for original material.
