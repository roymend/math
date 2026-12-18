# Degree-one maps that increase Heegaard genus

[Geometric topology](../) · **[Read the anonymous preprint (PDF, 11 pages)](degree-one.pdf)** · [LaTeX](source/degree-one.tex) · [Lean project](../../lean/kirby-3-33/) · [External hypotheses](../../lean/kirby-3-33/INPUTS.md)

Can the target of a degree-one map have larger Heegaard genus than its source? This paper proposes a negative answer to the monotonicity conjecture in [Problem 3.33 of *K3*](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf#page=155). Its examples use reducible targets.

## The main results

Write $g(Y)$ for Heegaard genus and $r(Y)$ for the minimum number of generators of the fundamental group. Write $d(N)$ for the least genus of a closed connected orientable three-manifold admitting a degree-one map to $N$.

- **[Theorem A](source/degree-one.tex#L73)** bounds $d(N)$ for a connected sum of at least two summands by $r(N)$ plus the largest Heegaard genus of a summand.
- **[Corollary B](source/degree-one.tex#L110)** applies this to four copies of a Boileau–Zieschang manifold of rank two and genus three. The source has genus at most 11 and the target has genus 12. With $k$ copies the bounds become $2k+3$ for the source and exactly $3k$ for the target, giving an unbounded increase.
- **[Corollary C](source/degree-one.tex#L614)** concerns the connected sum $N_k$ of $k$ copies of any fixed $Y$. For $k\ge 2$ the difference $d(N_k)-k\,r(Y)$ lies between zero and $g(Y)$. Consequently $d(N_k)/k$ tends to $r(Y)$.

## Reading the proof

The construction adds the same generating tuple to both ends of every punctured splitting. The [matching lemma](source/degree-one.tex#L232) uses it to identify adjacent ends. After the [pieces are joined](source/degree-one.tex#L408), only the two outer handlebodies remain. Figure 1 on page 2 shows the construction for four summands.

The individual boundary maps need not extend over balls. The proof [chooses paths between holes](source/degree-one.tex#L475) and [extends the map across one ball](source/degree-one.tex#L524). The key homology calculation takes place in a simply connected neighborhood. Figure 2 on page 8 shows the arcs used for this step.

## Scope and verification

The paper gives a mathematical argument for arbitrary summands. The [Lean statements](../../lean/kirby-3-33/Kirby333.lean) cover repeated sums under explicit hypotheses, including the piecewise linear constructions and the external results in the [input inventory](../../lean/kirby-3-33/INPUTS.md). The [verification record](../../lean/kirby-3-33/VERIFICATION.txt) reports the build, axiom audit and kernel replay. The existence of geometric data satisfying all the hypotheses remains outside the formalization.

## Rebuild the PDF

Run the following in [source/](source/) with Tectonic installed.

```sh
tectonic --untrusted degree-one.tex
```

The bibliography is embedded in the manuscript. Both vector figures are included. To regenerate them, run `python figures.py` with ReportLab 4.4.9 before compiling. The source was tested with Tectonic 0.17.0.

OpenAI Codex assisted in developing the mathematical argument, drafting the text and preparing the illustrations. The preprint is offered for independent review.
