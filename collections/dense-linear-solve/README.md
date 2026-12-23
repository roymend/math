# The arithmetic complexity of solving a linear system of equations

**[Read the paper (PDF, 27 pages)](dense-linear-solve.pdf)** · [Standalone LaTeX source ZIP](dense-linear-solve-source.zip) · [Browse the source](source/main.tex) · [Collections](../) · [Algebraic complexity](../../complexity-theory/algebraic-complexity/)

How much does it cost to solve $Ax=b$ for a single right-hand side? The matrix $A$ and vector $b$ have independent entries, and the circuit must compute an identity of rational functions. Both lower bounds apply even if only one prescribed coordinate of $x$ is requested.

## Results

**Theorem 1.1.** Counting additions, subtractions, multiplications and divisions, the arithmetic exponent is $9/4$ over every field of characteristic zero. It is also $9/4$ when the same gates and integer constants must work over all fields. The upper bound computes the entire solution.

**Theorem 1.2.** Over every field, even if the circuit is chosen separately for each field, the number of multiplications and divisions is at least

$$
10^{-18}\frac{n^2\log_2 n}{(\log_2\log_2 n)^{3/2}}
$$

for all sufficiently large $n$. Linear combinations are free, even with coefficients annihilated by all first partial derivatives. This rules out quadratic cost. The optimal exponent for circuits tailored to a fixed positive characteristic remains open.

## Reading the proofs

| Pages | Argument |
| --- | --- |
| 1–4 | Models, theorem statements and a common upper bound over all fields |
| 5–6 | The first characteristic-zero proof uses [Robert Andrews, Theorem 3.4](https://arxiv.org/abs/2208.01078) and extracts matrix multiplication of side $\lfloor n/4\rfloor$. |
| 6–8 | The direct proof isolates a product of pivots and extracts matrix multiplication of side $\lfloor n/3\rfloor$. |
| 9–15 | Mixed derivatives recover an ordered matrix product. The stopping rule groups repeated uses of each weight. |
| 15–20 | The geometric estimate and choice of parameters give the lower bound over every field. |
| 21–26 | Appendix A constructs a Euclidean sheet and bounds the cost of sharing one label. |
| 26–27 | Appendix B links the arguments to Lean and explains the scope of verification. The references follow. |

[SingleSolve](../../lean/single-solve/) proves the arithmetic exponent by the direct route. [PrimeBounds](../../lean/prime-bounds/) proves the every-field lower bound and the geometry used here. The argument through Andrews is a separate proof in the paper. Neither Lean project assumes that argument.

The individual manuscripts remain available for earlier citations to [the characteristic-zero proof](../../complexity-theory/algebraic-complexity/papers/SolveExponent.pdf), [the every-field bound](../../complexity-theory/algebraic-complexity/papers/LinearSolve.pdf) and [the sheet construction](../../tensor-geometry/papers/Sheets.pdf).

## Building the paper

Extract the ZIP or open the `source` directory. The single file `main.tex` includes the bibliography and all diagrams. Run the following command three times with pdfLaTeX to resolve the references and bookmarks.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

The published PDF was built with TeX Live 2026. No external data, shell escape or Lean installation is needed to compile the paper.
