# Approximation on cubic graphs

[Mathematics](../../) · [Complexity theory](../) · [Tensor geometry](../../tensor-geometry/) · [Lean projects](../../lean/)

A graph can describe a tensor by placing one binary equality test on each edge. At each vertex of a cubic graph the three incident bits give a local dimension of eight. The number of vertices determines the order of the tensor. These papers study algorithms that receive the graph as input.

| Paper | Article | Source | Proof guide |
| :--- | :--- | :--- | :--- |
| XIV | [Cubic graph tensors with seven equal objectives](papers/14-cubic-graph-tensors.pdf) | [TeX](papers/14-cubic-graph-tensors.tex) | [43 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-14) |
| XV | [Transferring cut gaps to succinct graph tensor problems](papers/15-gap-reductions.pdf) | [TeX](papers/15-gap-reductions.tex) | [64 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-15) |
| XVI | [From four-bit parity to sharp cut values on cubic networks](papers/16-parity-and-cuts.pdf) | [TeX](papers/16-parity-and-cuts.tex) | [24 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-16) |
| XVII | [From bounded-degree projection games to cubic graph tensors](papers/17-projection-games.pdf) | [TeX](papers/17-projection-games.tex) | [42 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-17) |

## The exact identity

Let $G$ be a loopless cubic multigraph on $n>0$ vertices and write $M$ for its maximum cut. Paper XIV constructs a simple triangle-free cubic graph on $21n$ vertices. On the new graph, seven quantities share the common value

$$
30n+M.
$$

These are the maximum cut, two geometric optima and four tensor exponents. The exponents allow ordinary or border rank, with or without the specified changes of coefficients at each power. This identity is unconditional. See the [formal equalities](../../lean/tensor-frontier/TensorFrontier/CubicRanks.lean) and the [extension to larger girth](../../lean/tensor-frontier/TensorFrontier/PlugGap.lean).

## Following the reduction

For the numerical hardness theorem, read the papers in the order of the reduction.

| Step | Paper | What the proof supplies |
| --- | --- | --- |
| Projection games to parity | [XVII](papers/17-projection-games.pdf) | An encoding of the input and a four-query test with bounded occurrences |
| Parity to cuts | [XVI](papers/16-parity-and-cuts.pdf) | A cubic network on $144m$ vertices with cut optimum $210m+2K$ where $K$ is the maximum number of the $m$ regularized equations that can hold simultaneously |
| Cuts to equal objectives | [XIV](papers/14-cubic-graph-tensors.pdf) | The graph transformation and the exact tensor and distance identities |
| Estimation problems | [XV](papers/15-gap-reductions.pdf) and [XVII](papers/17-projection-games.pdf) | Encodings, promises and separate error bounds for each objective |

## The hardness assumption

The numerical theorem starts from bounded-degree Label Cover with perfect completeness and soundness $1/250000$ in the stated word model. The external input is [Cohen-Addad, Karthik C. S. and Lee, Definition A.7 and the first assertion of Theorem A.8, p. 48](https://arxiv.org/pdf/2111.10912v1#page=48). The [Lean premise](../../lean/tensor-frontier/TensorFrontier/EdgeSource.lean) and [proof guide](../../lean/tensor-frontier/docs/PARITY.md#cover) explain the representation used by the reduction.

With that input, the [main result](../../lean/tensor-frontier/TensorFrontier/EdgeAccuracy.lean) gives relative error $10^{-4}$ on simple triangle-free cubic graphs, and a positive constant depending on the girth requirement for the larger-girth construction. For ordinary asymptotic rank, the error applies to its **base-two logarithm**. The [error analysis](../../lean/tensor-frontier/docs/PARITY.md#errors) also covers prescribed additive errors sublinear in the order of the graph.

## Checking the calculations

The [document checks](../../collections/tensor-frontier/CHECKS.md#reproducing-the-document-checks) include a short [finite check](../../collections/tensor-frontier/tools/check_parity.py) of the parity and cut calculations. The [concordance](../../collections/tensor-frontier/CONCORDANCE.md#paper-14) maps the arguments to Lean. The [verification record](../../lean/tensor-frontier/STATUS.md) distinguishes the exact results from the different hardness assumptions.
