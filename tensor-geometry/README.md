# Tensor geometry

[Mathematics](../) · [Complexity theory](../complexity-theory/) · [Collected papers](../collections/tensor-frontier/) · [Lean projects](../lean/)

A wire connecting two parties requires their indices to agree. At a spectral point, the logarithm of the value of a binary wire is the distance between its endpoints. The papers ask which distances are possible, how to extend a configuration and when geometry determines the asymptotic rank of a tensor.

## Adding a Euclidean sheet to a spectral space

**[Read the paper](papers/Sheets.pdf)** · [LaTeX](papers/Sheets.tex) · [Theorem in Lean](../lean/prime-bounds/PrimeBounds/Statements.lean#L22) · [Proof by section](../lean/prime-bounds/PROOFS.md#adding-a-euclidean-sheet-to-a-spectral-space)

Start with a flat inside a CAT(0) spectral space. Can a new Euclidean half-ball be attached along a chosen hyperplane without changing the prices of tensors on the old space? The relative sheet theorem gives such an extension and computes the distances from the new points to the old flat.

The two applications use different features of the construction.

- [One dense linear solve](../complexity-theory/algebraic-complexity/papers/LinearSolve.pdf) attaches sheets successively along different hyperplanes. Corollary 5.2 bounds the price for unit tips.
- [Frobenius-twisted multiplication](../complexity-theory/algebraic-complexity/papers/Frobenius.pdf) uses a ray opposite every direction of a plane. Corollaries 4.2 and 5.3 give the arrangement and the estimate for two long tips and one short tip.

The sheet theorem and these applications share the [PrimeBounds](../lean/prime-bounds/) project. The sheet paper stands on its own, outside the numbered collection.

## Spectral distances and tensor rank

| Paper | Article | Source | Proof guide |
| :--- | :--- | :--- | :--- |
| I | [Spectral prices for wires, stars and shared labels](papers/01-spectral-prices.pdf) | [TeX](papers/01-spectral-prices.tex) | [14 entries](../collections/tensor-frontier/CONCORDANCE.md#paper-1) |
| II | [A polygon inequality and the rank of odd cycle complements](papers/02-odd-cycle-complements.pdf) | [TeX](papers/02-odd-cycle-complements.tex) | [18 entries](../collections/tensor-frontier/CONCORDANCE.md#paper-2) |
| III | [A cone obstruction to the semidefinite bound for graph prices](papers/03-expander-prices.pdf) | [TeX](papers/03-expander-prices.tex) | [16 entries](../collections/tensor-frontier/CONCORDANCE.md#paper-3) |
| IV | [The excess in odd-order asymptotic tensor rank](papers/04-odd-order-tensors.pdf) | [TeX](papers/04-odd-order-tensors.tex) | [12 entries](../collections/tensor-frontier/CONCORDANCE.md#paper-4) |

**I** develops the price rules used in the other three papers. It also supplies tools for [weighted state sums and clique polynomials](../complexity-theory/algebraic-complexity/README.md#weighted-state-sums-and-clique-polynomials) and [binary graph tensors](../complexity-theory/approximation/).

**II** converts a distance inequality for odd polygons into an exact exponent. For the complement of a cycle of odd length $n\ge 5$, the normalized exponent over every field is

$$
\frac{(n-3)(n+2)^2}{4(n+1)}.
$$

**III** places points on a cone over the complement of a graph. On the expander family in the paper, the CAT(0) relaxation exceeds the Max-Cut semidefinite bound by more than $1/500$ of the edge count. This is a statement about the relaxation. Whether a given configuration comes from a spectral point is a separate question.

**IV** studies general tensors of order $2m+1$. Optimizing also over the common dimension cap, the worst asymptotic rank exponent is $m+\Theta(1/m)$ uniformly over fields. The leading constant and the exact order-three value remain open.

## Proofs and sources

The [formal overview](../lean/tensor-frontier/README.md#tensor-geometry) links to the principal statements for I–IV. See the [concordance](../collections/tensor-frontier/CONCORDANCE.md) for intermediate results and the [document checks](../collections/tensor-frontier/CHECKS.md) for the five finite certificates in II.

Each article has a self-contained TeX source. From the repository root, rebuild the sheet paper with [Tectonic](https://tectonic-typesetting.github.io/) as follows.

```sh
tectonic --untrusted tensor-geometry/papers/Sheets.tex
```

For I–IV, the [collection build](../collections/tensor-frontier/CHECKS.md#reproducing-the-document-checks) also regenerates the page references and proof indexes.
