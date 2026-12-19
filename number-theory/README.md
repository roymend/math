# Number theory

[Mathematics](../) · [Spectral estimate (PDF, 12 pages)](papers/divisor-correlation.pdf) · [Reflection identity (PDF, 8 pages)](papers/unitary-reflection.pdf) · [Reproducing the checks](#reproducing-the-checks)

## Shifted prime correlations

The von Mangoldt function $\Lambda(n)$ equals $\log p$ when $n$ is a positive power of a prime $p$ and vanishes otherwise. A positive lower bound for the average of $\Lambda(n)\Lambda(n+2)$ along arbitrarily large intervals of the form $X<n\le 2X$ would imply infinitely many twin primes. The contribution of higher prime powers tends to zero. These two drafts study how much of that average can be recovered from divisors.

Both papers were generated with OpenAI Codex and are presented for independent review. Their correctness and originality remain to be assessed. Neither gives the required lower bound or a new bound on prime gaps. Neither has a Lean formalization.

### A spectral estimate for shifted Möbius divisor correlations

**[Paper](papers/divisor-correlation.pdf)** · [LaTeX](papers/divisor-correlation.tex) · [Exact arithmetic checks](check_spectral.py)

For divisors $d$ of $n$ and $e$ of $n+2$, the Chinese remainder theorem predicts a density for the two divisibilities. [Theorem 1](papers/divisor-correlation.tex#L65) estimates the aggregate error when one divisor carries a Möbius weight and the other can carry any weight of absolute value at most one.

Write $u\le v$ for the exponents of the divisor lengths $X^u$ and $X^v$, with $u\ge 1/2$. The comparison below concerns the region where the error can be excluded from the limiting distribution.

| Range | [Pouly, Proposition 3.3](https://hexagonmath.org/pdf/2611.01206v1#page=9) | Proposed estimate |
| --- | --- | --- |
| Region | $7u+6v<7$ | $2u+5v<4$ |
| Equal lengths | $u=v<7/13$ | $u=v<4/7$ |
| At $u=1/2$ | $v<7/12$ | $v<3/5$ |

For instance, at $u=v=11/20$ the draft gives an error of $O_\varepsilon(X^{1-3/160+\varepsilon})$ for smooth weights. The exponent $4/7$ describes divisor lengths. It gives no corresponding level of distribution for primes in residue classes.

The [second moment argument](papers/divisor-correlation.tex#L147) keeps two variables smooth so that the [Deshouillers–Iwaniec estimate](papers/divisor-correlation.tex#L202) applies. The [proper-divisor formula](papers/divisor-correlation.tex#L367) isolates a signed sum over pairs of proper divisors with product at most $X^{9/10+\varepsilon}$. A [model of the remaining parity problem](papers/divisor-correlation.tex#L397) illustrates why the support restrictions alone do not give a lower bound.

### Unitary divisors and a reflection identity for shifted prime correlations

**[Paper](papers/unitary-reflection.pdf)** · [LaTeX](papers/unitary-reflection.tex) · [Numerical checks](check_reflection.py) · [Recorded results](reflection-run.txt)

A divisor $d$ of $m$ is unitary if it is coprime to $m/d$. The draft defines $E(m)$ by taking the alternating sum of the distances from $\log d$ to $(\log m)/2$ over unitary divisors. Complementary divisors cancel whenever $m$ has an odd number of distinct prime factors. In particular, $E$ vanishes on every prime power.

For a fixed nonzero even shift $h$, [Theorem 1](papers/unitary-reflection.tex#L64) proposes that the normalized averages of $E(m)E(m+h)$ and $\Lambda(m)\Lambda(m+h)$ differ by $O_\varepsilon((\log X)^{-2+\varepsilon})$. The [series of differences](papers/unitary-reflection.tex#L246) then converges after weighting by $1/m$. The [first cases](papers/unitary-reflection.tex#L275) illustrate the cancellation problem. For example, $E(210)E(212)<0$.

## Reproducing the checks

Run these commands from this directory with Python 3.10 or later. The spectral check uses the standard library. The reflection check also needs NumPy.

~~~sh
python check_spectral.py
python check_reflection.py --check 25000 100000 1000000
~~~

The first program checks the exponent inequalities with rational arithmetic, the Möbius splitting identity, the congruences and the grouping of the phases. The second compares two evaluations of the reflected weight on $2\le m\le25001$. The checks cover finite calculations. The analytic estimates require separate mathematical review.

To reproduce the [full table](papers/unitary-reflection.tex#L289), run the longer calculation below.

~~~sh
python check_reflection.py --chunk 1000000 --check 25000 100000 1000000 10000000 100000000 300000000
~~~

In the [recorded output](reflection-run.txt), `LL`, `EE` and `TT` are the three shifted averages in the paper. The columns `pos` and `neg` give the magnitudes of the positive and negative contributions to `EE`. The unweighted twin count uses the full interval $[X,2X)$ for the smaller prime.

To rebuild the papers with Tectonic, run the following from the same directory.

~~~sh
tectonic --untrusted papers/divisor-correlation.tex
tectonic --untrusted papers/unitary-reflection.tex
~~~
