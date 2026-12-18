# Quantitative lower bounds for binary 3-SAT on tapes and in Boolean circuits

[Complexity theory](../) · **[Read the research draft (PDF, 20 pages)](papers/binary-3sat-lower-bound.pdf)** · [LaTeX](papers/binary-3sat-lower-bound.tex) · [Python checks](check_walk.py)

How much work does a machine need to decide whether a 3-CNF formula is satisfiable? The paper measures the input length $M$ in bits, including the binary names of the variables. It proposes a quantitative refinement of [Yilin Liu’s multitape lower bound](https://hexagonmath.org/pdf/2612.03277v1).

For a standard deterministic multitape Turing machine with unbounded work space, the draft proposes a worst-case time lower bound of $\Omega(M(\log M)^{27/(25k)})$. It proposes the same lower bound on the size of fan-in-two Boolean circuits of arbitrary depth. The constant $k$ measures how many positions a compression step combines. The comparison uses the parameter choices in Liu’s proof, whose theorem leaves the positive logarithmic exponent unspecified.

## Reading the argument

- [Theorems 1 and 2](papers/binary-3sat-lower-bound.tex#L68) give the time and circuit bounds. [Proposition 3](papers/binary-3sat-lower-bound.tex#L92) explains why a machine with arbitrarily many free states for each input length can answer in one scan.
- [Lemma 5](papers/binary-3sat-lower-bound.tex#L162) pairs consecutive demands along a walk. [Lemma 9](papers/binary-3sat-lower-bound.tex#L348) estimates the work needed to expand only the largest local contractions.
- [Section 7](papers/binary-3sat-lower-bound.tex#L551) groups twelve compression blocks to obtain thirteen rounds of energy savings. The extra saving absorbs the logarithmic losses in the intermediate bounds.

## Scope and checks

This is a research draft for independent review. The argument has no Lean formalization. The [check script](check_walk.py) verifies numerical inequalities with exact rational arithmetic and enumerates wire assignments in three small examples. These tests cover finite parts of the construction and leave the asymptotic argument to mathematical review.

Run the checks from this directory with Python 3.10 or later. They use only the standard library.

```sh
python check_walk.py
```

To rebuild the PDF with Tectonic, run the following from the same directory.

```sh
tectonic --untrusted papers/binary-3sat-lower-bound.tex
```
