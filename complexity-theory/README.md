# Complexity theory

[Mathematics](../) · [Tensor geometry](../tensor-geometry/) · [Collected papers](../collections/tensor-frontier/) · [Lean proofs](../lean/)

The 16 papers here study three kinds of inputs. A dense solve takes formal entries of a matrix and a right-hand side. Graph polynomials encode patterns by summing monomials. In the approximation problems, a graph of growing size describes a tensor whose local dimensions stay fixed.

| Guide | Starting point | Further reading |
| --- | --- | --- |
| [Algebraic complexity](algebraic-complexity/) | [One dense linear solve](algebraic-complexity/papers/SolveExponent.pdf) | [All fields](algebraic-complexity/papers/LinearSolve.pdf) · [Frobenius twist](algebraic-complexity/papers/Frobenius.pdf) · [Weighted state sums](algebraic-complexity/papers/05-weighted-state-sums.pdf) · [Clique polynomials](algebraic-complexity/papers/06-clique-polynomials.pdf) |
| [Graph polynomials and symmetry](graph-polynomials/) | [A two-variable counterexample](graph-polynomials/papers/11-subgraph-counterexample.pdf) | [Graph width](graph-polynomials/README.md#width-and-cancellation) · [Square and rectangular symmetry](graph-polynomials/README.md#symmetry-and-matrix-shape) · [Injective maps](graph-polynomials/README.md#injective-maps-and-unused-positions) |
| [Approximation on cubic graphs](approximation/) | [Seven equal objectives](approximation/papers/14-cubic-graph-tensors.pdf) | [Cut gaps](approximation/papers/15-gap-reductions.pdf) · [Parity](approximation/papers/16-parity-and-cuts.pdf) · [Projection games](approximation/papers/17-projection-games.pdf) |

## Connections to tensor geometry

- The all-field solve bound and the characteristic-two product bound use [*Adding a Euclidean sheet to a spectral space*](../tensor-geometry/papers/Sheets.pdf). Its [Lean proof](../lean/prime-bounds/PROOFS.md#adding-a-euclidean-sheet-to-a-spectral-space) is shared by both applications.
- [Spectral prices for wires, stars and shared labels](../tensor-geometry/papers/01-spectral-prices.pdf) gives the price estimates used for weighted state sums and clique polynomials. The resulting bounds can still apply after taking limits of coefficients.
- The same price rules allow a cubic graph to encode several tensor exponents exactly. The [approximation guide](approximation/) separates these identities from the external premise for the numerical hardness theorem.

## Following the proofs

Each subject guide links PDFs, LaTeX sources and formal statements. Papers V–XVII also appear in [the collection](../collections/tensor-frontier/) with the four tensor geometry papers I–IV. Use the [concordance](../collections/tensor-frontier/CONCORDANCE.md) to move from a paper section to the corresponding Lean declarations.
