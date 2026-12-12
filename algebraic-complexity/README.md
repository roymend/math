# The arithmetic exponent of one dense linear solve

[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean proofs](SingleSolve/) · [Axiom audit](Audit.lean)

How many arithmetic operations does it take to solve $Ax=b$ for a generic $n \times n$ matrix and a single right-hand side? **The optimal exponent is $9/4$, even if the circuit only has to return one prescribed coordinate of $x$.** The coordinate may depend on $n$.

The result holds in two settings.

- **Characteristic zero.** The circuit family may be tailored to any fixed field of characteristic zero.
- **Uniform across fields.** For each dimension, the same gates and integer constants must work over every field. Specializing to the rationals gives the lower bound. The upper bound uses matrix multiplication circuits over the integers.

The proof leaves open whether a circuit family tailored to a fixed positive characteristic can do better.

## Model and bounds

The entries of $A$ and $b$ are independent indeterminates. Each addition, subtraction, multiplication, or division costs one gate. Intermediate values can be reused freely. Correctness means equality in the rational function field, and each divisor must be a nonzero rational function. A circuit can therefore have poles at particular nonsingular numerical inputs.

For $n \ge 6$, every size-$s$ circuit in either setting that computes one prescribed coordinate satisfies

$$
s \ge \frac{\lfloor n/3\rfloor^{9/4}}{18}.
$$

For every $\varepsilon>0$, the full solution can be computed in $O_\varepsilon(n^{9/4+\varepsilon})$ gates. The exponent is the infimum of the achievable powers of $n$.

## Proof and formalization

The main reduction turns a circuit for one coordinate into a geometric border-rank bound of $18s$ for square matrix multiplication of side $m$ whenever $3m \le n$. Clearing divisions costs at most three multiplications per gate. A weighted substitution isolates a product of pivot powers in the denominator. A three-block matrix then recovers the matrix multiplication tensor from the trilinear part, with at most six rank-one terms per multiplication. Characteristic zero ensures that the resulting row weights are invertible.

The matching upper bound uses recursive block inversion. The matrix multiplication bounds come from [OpenAI family 379](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/379.md), including the [integral upper bound](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean).

All declarations below are in the `SingleSolve` namespace.

| Result | Lean declarations |
| --- | --- |
| Border-rank reduction and gate lower bound | [`solve_border`, `solve_lower`](SingleSolve/Lower.lean) |
| Equivalence with $Ax=b$ and the coordinate formula $(A^{-1}b)_i$ | [`system_iff`, `correct_iff_inverse`](SingleSolve/Exponent.lean) |
| Uniform construction and specialization | [`uniform_upper`, `specialize`](SingleSolve/Uniform.lean) |
| Characteristic-zero exponents | [`solve_exponent`, `coordinate_exponent`](SingleSolve/Exponent.lean) |
| Exponents for one circuit family over all fields | [`all_fields_exponent`, `all_fields_coordinate_exponent`](SingleSolve/Across.lean) |

## File guide

Start with the [paper](paper.pdf) for the mathematical argument. To see the final theorem statements in Lean, open [Exponent.lean](SingleSolve/Exponent.lean) for characteristic zero or [Across.lean](SingleSolve/Across.lean) for the all-fields model.

- [`SingleSolve/`](SingleSolve/) contains 18 modules that together prove the results. Each covers a step of the argument, so a reader can inspect the [diagonal pole argument](SingleSolve/Orbit.lean) or the [block inversion formula](SingleSolve/Schur.lean) independently.
- [`SingleSolve.lean`](SingleSolve.lean) imports the entire proof. [`Audit.lean`](Audit.lean) asks Lean which axioms the main theorems use.
- [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and [`lake-manifest.json`](lake-manifest.json) specify the compiler, build targets, and dependency versions. [`verify.py`](verify.py) runs the checks.
- [`paper.tex`](paper.tex) is the source of [`paper.pdf`](paper.pdf).

## Verify the proofs

Install Git, Python 3.10 or later, and [Elan](https://github.com/leanprover/elan) with `lake` on your path. From the repository root, run

```sh
cd algebraic-complexity
python3 verify.py
```

The [verification script](verify.py) fetches the pinned OpenAI sources, downloads the mathlib cache, builds [SingleSolve](SingleSolve.lean) with [Lean 4.34.1](lean-toolchain), and checks the 12 declarations in [Audit.lean](Audit.lean). The first build compiles the OpenAI dependency and may take some time.

A successful run ends with `All 12 axiom checks passed.` The audit checks that each declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
