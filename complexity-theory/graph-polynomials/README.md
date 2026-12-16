# Graph polynomials and symmetry

[Mathematics](../../) · [Complexity theory](../) · [Tensor geometry](../../tensor-geometry/) · [Lean projects](../../lean/)

A bipartite graph can specify a polynomial in the entries of a matrix. Assign a row to each left vertex and a column to each right vertex. Multiply the entries selected by the edges and sum over the assignments. Which assignments may coincide, and how the matrix dimensions grow, can change the complexity of the resulting polynomial.

The papers below are papers VII–XIII of [*Tensor Geometry and Classical Complexity*](../../collections/tensor-frontier/). For a short example, start with [XI](papers/11-subgraph-counterexample.pdf).

| Paper | Article | Source | Proof guide |
| :--- | :--- | :--- | :--- |
| VII | [Short graph witnesses for arithmetic width](papers/07-graph-width.pdf) | [TeX](papers/07-graph-width.tex) | [19 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-7) |
| VIII | [Width and cancellation in homomorphism polynomials](papers/08-homomorphism-width.pdf) | [TeX](papers/08-homomorphism-width.tex) | [41 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-8) |
| IX | [Gate orbits, rigid circuits and width on square matrices](papers/09-symmetric-circuits.pdf) | [TeX](papers/09-symmetric-circuits.tex) | [40 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-9) |
| X | [When gate orbits characterize treewidth on rectangular matrices](papers/10-rectangular-symmetry.pdf) | [TeX](papers/10-rectangular-symmetry.tex) | [21 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-10) |
| XI | [A two-variable counterexample to the logical vertex cover conjecture](papers/11-subgraph-counterexample.pdf) | [TeX](papers/11-subgraph-counterexample.tex) | [15 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-11) |
| XII | [Matching number and injective polynomials with unused positions](papers/12-injective-polynomials.pdf) | [TeX](papers/12-injective-polynomials.tex) | [32 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-12) |
| XIII | [Deleting rows and columns in full-size subgraph polynomials](papers/13-saturated-patterns.pdf) | [TeX](papers/13-saturated-patterns.tex) | [18 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-13) |

## Width and cancellation

**VII** finds small witnesses inside graphs of large width. **VIII** uses them to classify homomorphism polynomials over fields of characteristic zero, where different vertices may receive the same label. The lower bounds draw on the [weighted state sums of paper V](../algebraic-complexity/papers/05-weighted-state-sums.pdf).

| Arithmetic model | Width of the patterns |
| --- | --- |
| Circuits | Treewidth |
| Algebraic branching programs | Pathwidth |
| Formulas | Treedepth |

For a single pattern of polynomial degree, bounded width in the corresponding row characterizes polynomial size. The results on reduced sums allow cancellation. They impose polynomial degree and list length and specify alternatives on pattern size, unused positions or coefficient relations. The [formal statement](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean) gives the hypotheses for each case.

## Symmetry and matrix shape

**IX** studies which polynomials admit symmetric computations on square matrices. A gate orbit counts the distinct images of a gate under the input symmetries. Bounds on this number and bounds on the total number of gates have different meanings.

**X** treats rectangular matrices. A single polynomial bound in the sum of the dimensions characterizes bounded-treewidth presentations on exactly the schedules where that sum is polynomial in the smaller dimension once both are large. Separate orbit bounds on the two sides work at every aspect ratio. The [rectangular proof guide](../../lean/tensor-frontier/docs/RECTANGLES.md) gives the counterexample and the precise quantifiers.

## Injective maps and unused positions

**XI** uses every column and joins the first half of the rows to every column. Both this pattern and its bipartite complement need large vertex covers. Yet its normalized polynomial has counting width at most two and admits rigid symmetric circuits of quadratic size. See the [three implications of Conjecture 7.7](../../lean/tensor-frontier/TensorFrontier/RowCounterexample.lean).

**XII** asks what happens when both sides have growing numbers of unused positions. For simple patterns without isolated vertices, bounded matching number then characterizes bounded counting width. The corresponding ordinary arithmetic test requires at least a fixed positive power of the host size in unused positions on each side.

**XIII** lets the pattern fill the host. For Boolean patterns with boundedly many distinct rows, bounded counting width is equivalent to being able to delete a bounded number of rows and columns so that membership depends on one coordinate. The [deletion criterion](../../lean/tensor-frontier/TensorFrontier/DeletionLogic.lean) and the [arithmetic bounds](../../lean/tensor-frontier/TensorFrontier/DeletionArithmetic.lean) have different growth hypotheses.

## Sources and verification

The [formal overview](../../lean/tensor-frontier/README.md#classical-complexity) links the classification theorems and counterexamples to their hypotheses. See the [references](../../lean/tensor-frontier/REFERENCES.md) for the questions in the literature, the [concordance](../../collections/tensor-frontier/CONCORDANCE.md#paper-7) for each step of the proofs and the [build guide](../../collections/tensor-frontier/CHECKS.md#reproducing-the-document-checks) for the papers and indexes.
