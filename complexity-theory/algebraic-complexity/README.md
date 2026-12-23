# Algebraic complexity

[Mathematics](../../) · [Complexity theory](../) · [Tensor geometry](../../tensor-geometry/) · [Lean projects](../../lean/)

The first three papers study exact rational functions of matrix entries. Papers V and VI of [*Tensor Geometry and Classical Complexity*](../../collections/tensor-frontier/) study formal polynomials, including limits of their coefficients. The distinction matters over finite fields.

## Linear algebra

| Paper | Files | Lean |
| --- | --- | --- |
| The arithmetic exponent of one dense linear solve in characteristic zero | [PDF](papers/SolveExponent.pdf) · [TeX](papers/SolveExponent.tex) | [Characteristic zero](../../lean/single-solve/SingleSolve/Exponent.lean) · [Uniform across fields](../../lean/single-solve/SingleSolve/Across.lean) |
| A superquadratic lower bound for one dense linear solve | [PDF](papers/LinearSolve.pdf) · [TeX](papers/LinearSolve.tex) | [Solve theorems](../../lean/prime-bounds/PrimeBounds.lean#L44) |
| A lower bound for Frobenius-twisted matrix multiplication in characteristic two | [PDF](papers/Frobenius.pdf) · [TeX](papers/Frobenius.tex) | [Trace and product theorems](../../lean/prime-bounds/PrimeBounds.lean#L70) |

All three papers concern **identities of rational functions** in independent input variables. Computed values can be reused freely. A divisor must be a nonzero rational function, so a circuit may have poles at particular nonsingular inputs. Over a finite field, agreement only on field-valued inputs is a different requirement.

## One dense linear solve

**[The arithmetic complexity of solving a linear system of equations](../../collections/dense-linear-solve/dense-linear-solve.pdf)** · [Reading guide and Lean proofs](../../collections/dense-linear-solve/) · [Standalone source ZIP](../../collections/dense-linear-solve/dense-linear-solve-source.zip)

The combined paper gives both characteristic-zero arguments, through Robert Andrews's theorem and by direct extraction from three blocks. It also develops the lower bound over every field, including the geometric construction used in its proof.

Let $A$ be a generic $n \times n$ matrix and let $b$ be a single right-hand side. Both lower bounds apply even to one prescribed coordinate of $A^{-1}b$. The coordinate may depend on $n$.

### Characteristic zero and algorithms uniform across fields

**The optimal exponent is $9/4$** in both of the following models.

- Over a fixed field of characteristic zero, the circuit family may be tailored to the field.
- For a family uniform across fields, the same gates and integer constants must work over every field for each dimension. Specializing to the rationals gives the lower bound. The upper bound uses matrix multiplication circuits over the integers.

Each addition, subtraction, multiplication or division costs one gate. For $n \ge 6$, every size-$s$ circuit computing one prescribed coordinate satisfies

$$
s \ge \frac{\lfloor n/3\rfloor^{9/4}}{18}.
$$

For every $\varepsilon>0$, the full solution can be computed in $O_\varepsilon(n^{9/4+\varepsilon})$ gates. The exponent is the infimum of the achievable powers of $n$.

### Circuits tailored to any field

For every sufficiently large $n$, over **every field**, the number $s$ of multiplications and divisions satisfies

$$
s \ge 10^{-18}\frac{n^2\log_2 n}{(\log_2\log_2 n)^{3/2}}.
$$

The threshold is independent of the field. Linear combinations are free, even with coefficients annihilated by all first partial derivatives. In characteristic $p$ this includes every $p$-th power in the rational function field. The proof groups repeated uses of weights into intervals and extracts an ordered matrix product by mixed differentiation.

This rules out quadratic cost. The optimal exponent for a circuit family tailored to a fixed positive characteristic remains open.

## Frobenius-twisted multiplication

In characteristic two, let $X^{[2]}$ denote the entrywise square of $X$. Computing $X^{[2]}Y$, $XY^{[2]}$ or even the scalar $\operatorname{tr}(X^{[2]}YZ)$ for $m \times m$ matrices takes

$$
\Omega\!\left(m^{2+1/90000}\right)
$$

multiplications and divisions. Here only base-field coefficients are free, and squaring counts as a multiplication. The proof uses an exterior-algebra identity to control the two copies of the squared input.

## Shared tensor geometry

[*Adding a Euclidean sheet to a spectral space*](../../tensor-geometry/papers/Sheets.pdf) constructs a Euclidean half-ball along a specified flat while preserving tensor prices throughout the old space. The solve proof adds several sheets along different hyperplanes. The twisted-product proof uses a single new segment opposite every direction in an old plane.

[Geometry guide](../../tensor-geometry/) · [Sheet paper source](../../tensor-geometry/papers/Sheets.tex) · [Sheet theorem](../../lean/prime-bounds/PrimeBounds/Statements.lean#L22) · [Proof by section](../../lean/prime-bounds/PROOFS.md#adding-a-euclidean-sheet-to-a-spectral-space)

## Weighted state sums and clique polynomials

| Paper | Article | Source | Proof guide |
| :--- | :--- | :--- | :--- |
| V | [Weighted state sums and coefficient limits in three arithmetic models](papers/05-weighted-state-sums.pdf) | [TeX](papers/05-weighted-state-sums.tex) | [7 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-5) |
| VI | [Arithmetic lower bounds for clique polynomials with missing terms](papers/06-clique-polynomials.pdf) | [TeX](papers/06-clique-polynomials.tex) | [58 entries](../../collections/tensor-frontier/CONCORDANCE.md#paper-6) |

A state sum labels the edges of a fixed graph, takes one table entry per vertex and adds the products over all labelings. Paper V allows a different nonzero coefficient for each labeling. Its lower bounds for split grids, complete binary trees and paths feed into the results on [homomorphism polynomials](../graph-polynomials/).

Paper VI also allows missing terms. Fix $2\le r\le k$, take $k$ color classes of size $q$ and retain at least $q^h$ terms of the $r$-uniform clique polynomial. Give them arbitrary nonzero coefficients. Over any field, for all sufficiently large $q$ the degree-component border circuit cost exceeds $q^b$ for each fixed

$$
0 \le b < \frac{h}{\sqrt{8\lceil k/r\rceil}}.
$$

The paper gives two proofs of $\mathsf{VFPT}\subsetneq\mathsf{VW}[1]$. The [explicit parameter result](../../lean/tensor-frontier/TensorFrontier/ExplicitClique.lean) treats ordinary clique polynomials with vertex and edge variables. These are arithmetic results. Boolean clique detection remains a separate question.

## Building the papers

Each TeX file includes its bibliography and any diagrams. To rebuild the linear algebra papers with [Tectonic](https://tectonic-typesetting.github.io/), run these commands from the repository root.

```sh
tectonic --untrusted complexity-theory/algebraic-complexity/papers/SolveExponent.tex
tectonic --untrusted complexity-theory/algebraic-complexity/papers/LinearSolve.tex
tectonic --untrusted complexity-theory/algebraic-complexity/papers/Frobenius.tex
```

The [sheet paper](../../tensor-geometry/README.md#proofs-and-sources) has a separate build command. For papers V and VI the [collection build](../../collections/tensor-frontier/CHECKS.md#reproducing-the-document-checks) also updates the proof indexes.

## Finding the proofs

### PrimeBounds

The superquadratic lower bound, the Frobenius product and the sheet construction share the [PrimeBounds project](../../lean/prime-bounds/). The [paper-to-proof guide](../../lean/prime-bounds/PROOFS.md) maps sections and lemmas to source files. Start with the [main theorems](../../lean/prime-bounds/PrimeBounds.lean), the [circuit definitions](../../lean/prime-bounds/PrimeBounds/Core.lean) or the [geometric statements](../../lean/prime-bounds/PrimeBounds/Statements.lean). The [source notes](../../lean/prime-bounds/SOURCES.md) identify the public dependencies and their revisions.

### SingleSolve

The characteristic-zero reduction turns a circuit for one coordinate into a geometric border-rank bound of $18s$ for square matrix multiplication of side $m$ whenever $3m \le n$. Clearing divisions costs at most three multiplications per gate. A weighted substitution isolates a product of pivot powers in the denominator. A three-block matrix then recovers the matrix multiplication tensor from the trilinear part, with at most six rank-one terms per multiplication. Characteristic zero ensures that the resulting row weights are invertible.

The matching upper bound uses recursive block inversion. The matrix multiplication bounds come from [OpenAI family 379](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/379.md), including the [integral upper bound](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean).

All declarations below are in the `SingleSolve` namespace.

| Result | Lean declarations |
| --- | --- |
| Border-rank reduction and gate lower bound | [`solve_border`, `solve_lower`](../../lean/single-solve/SingleSolve/Lower.lean) |
| Equivalence with $Ax=b$ and the coordinate formula $(A^{-1}b)_i$ | [`system_iff`, `correct_iff_inverse`](../../lean/single-solve/SingleSolve/Exponent.lean) |
| Uniform construction and specialization | [`uniform_upper`, `specialize`](../../lean/single-solve/SingleSolve/Uniform.lean) |
| Characteristic-zero exponents | [`solve_exponent`, `coordinate_exponent`](../../lean/single-solve/SingleSolve/Exponent.lean) |
| Exponents for one circuit family over all fields | [`all_fields_exponent`, `all_fields_coordinate_exponent`](../../lean/single-solve/SingleSolve/Across.lean) |

[`SingleSolve.lean`](../../lean/single-solve/SingleSolve.lean) imports the 18 [proof modules](../../lean/single-solve/SingleSolve/), including the [diagonal pole argument](../../lean/single-solve/SingleSolve/Orbit.lean) and [block inversion formula](../../lean/single-solve/SingleSolve/Schur.lean).

### TensorFrontier

The [concordance for V](../../collections/tensor-frontier/CONCORDANCE.md#paper-5) explains how the weighted lower bounds survive changes of coefficients. The [concordance for VI](../../collections/tensor-frontier/CONCORDANCE.md#paper-6) traces both proofs of the separation. The [full arithmetic results](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean) use the [all-field existence proof](../../lean/tensor-frontier/TensorFrontier/FlatExistence.lean).

## Verifying the proofs

The linear algebra projects use Lean 4.34.1. Install Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan) with `lake` on your path. Run each command from the repository root.

**PrimeBounds** covers the two lower bounds and the geometry paper. On Linux, the following command checks all 55 axiom reports and replays the named declarations and their dependencies from an empty kernel environment.

```sh
python3 lean/prime-bounds/verify.py --low-maps --threads 1 --replay
```

The full check includes the proof of existence of spectral flats over every field and can take many hours. See the [build instructions](../../lean/prime-bounds/README.md#verification) for resource requirements, a smaller component check and the verification record.

**SingleSolve** covers characteristic zero and the uniform result.

```sh
python3 lean/single-solve/verify.py
```

The [verifier](../../lean/single-solve/verify.py) fetches the pinned OpenAI sources, downloads the Mathlib cache, builds the proof and checks the 12 declarations in [Audit.lean](../../lean/single-solve/Audit.lean). A successful run ends with `All 12 axiom checks passed.`

Both projects reject dependencies on axioms other than `propext`, `Classical.choice` and `Quot.sound`.

**TensorFrontier** covers papers V and VI. Use the [full build](../../lean/tensor-frontier/docs/BUILD.md#what-to-run) to include the proof of existence of spectral flats. The [verification record](../../lean/tensor-frontier/STATUS.md) distinguishes compilation, axiom checks and additional kernel replay.
