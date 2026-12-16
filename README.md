# Mathematics

Research papers, LaTeX sources and formal proofs in geometric topology and algebraic complexity. Each paper is available as a PDF. The four algebraic complexity papers also have Lean 4 formalizations.

## Geometric topology

**[Isotopy of connected surfaces in three-space and the three-sphere](geometric-topology/surface-isotopy/isotopy.pdf)**

[Reading guide](geometric-topology/surface-isotopy/) · [LaTeX source](geometric-topology/surface-isotopy/source/) · [Decision algorithm](geometric-topology/surface-isotopy/source/chapter17.tex)

When can one embedded surface be carried onto another by a continuous motion of the surrounding space? This manuscript proposes a decision procedure for connected closed tame surfaces of arbitrary genus in $\mathbb{R}^3$ and $S^3$, given finite piecewise linear models. The central question is whether a **single surface map** extends over both complementary regions.

The proposed proof is open for review. Its main new claim concerns recognition of relative Heegaard splittings with the boundary fixed. The [reading guide](geometric-topology/surface-isotopy/#reading-guide) locates that claim and the arguments supporting it.

## Complexity theory

How many arithmetic operations does it take to solve one dense linear system? The first two papers study this question in different computational models. The last two develop a related lower bound in characteristic two and the geometry behind both lower-bound arguments.

| Paper | PDF and source | Lean project |
| --- | --- | --- |
| The arithmetic exponent of one dense linear solve | [PDF](complexity-theory/algebraic-complexity/papers/SolveExponent.pdf) · [TeX](complexity-theory/algebraic-complexity/papers/SolveExponent.tex) | [SingleSolve](complexity-theory/algebraic-complexity/lean/single-solve/) |
| A superquadratic lower bound for one dense linear solve | [PDF](complexity-theory/algebraic-complexity/papers/LinearSolve.pdf) · [TeX](complexity-theory/algebraic-complexity/papers/LinearSolve.tex) | [PrimeBounds](complexity-theory/algebraic-complexity/lean/prime-bounds/) |
| A lower bound for Frobenius-twisted matrix multiplication in characteristic two | [PDF](complexity-theory/algebraic-complexity/papers/Frobenius.pdf) · [TeX](complexity-theory/algebraic-complexity/papers/Frobenius.tex) | [PrimeBounds](complexity-theory/algebraic-complexity/lean/prime-bounds/) |
| Adding a Euclidean sheet to a spectral space | [PDF](complexity-theory/algebraic-complexity/papers/Sheets.pdf) · [TeX](complexity-theory/algebraic-complexity/papers/Sheets.tex) | [PrimeBounds](complexity-theory/algebraic-complexity/lean/prime-bounds/) |

The [algebraic complexity guide](complexity-theory/algebraic-complexity/) compares the circuit models and links the main results to their Lean declarations. For reproducibility, see the [verification commands](complexity-theory/algebraic-complexity/README.md#verifying-the-proofs) and the [PrimeBounds paper-to-proof guide](complexity-theory/algebraic-complexity/lean/prime-bounds/PROOFS.md).
