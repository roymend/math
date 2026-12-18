# Degree-one maps and Heegaard genus in Lean

[Lean projects](../) · [Geometric topology](../../geometric-topology/) · [Paper (PDF)](../../geometric-topology/degree-one-maps/degree-one.pdf) · [Reading guide and sources](../../geometric-topology/degree-one-maps/) · [External hypotheses](INPUTS.md)

This project checks a geometric argument for a negative answer to [Problem 3.33 in K3, p. 155](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf#page=155), **conditional on explicit external topology results**. The targets in the examples are reducible. No conclusion about irreducible targets is claimed.

## What is checked

Let $g$ be Heegaard genus, $r$ the minimum number of generators of the fundamental group, and $d(N)$ the least genus among closed connected orientable sources admitting a degree-one map to $N$.

| Declaration in namespace `Kirby333` | Conclusion |
| --- | --- |
| `upper` | For $k\ge 2$ there is a degree-one source for $N=\#^kY$ of genus at most $r(N)+g(Y)$. |
| `eleven_twelve` | Some degree-one map has $g(M)\le 11$ and $g(N)=12$. |
| `counterexample` | The universal implication $\deg f=1\Rightarrow g(M)\ge g(N)$ is false. |
| `unbounded` | For every natural number $n$ there is an example with $g(M)+n<g(N)$. |
| `sandwich` | $k r(Y)\le d(\#^kY)\le k r(Y)+g(Y)$ for $k\ge 2$. |
| `stable_genus` | $d(\#^kY)/k\longrightarrow r(Y)$ in $\mathbb R$ for every such $Y$ and every choice of its repeated sums. |

The public theorem statements are in [Kirby333.lean](Kirby333.lean). The proofs of the estimates and limit are in [Results.lean](Kirby333/Results.lean). The public results cover repeated sums, which suffice for both questions. [Theorem A in the paper](../../geometric-topology/degree-one-maps/source/degree-one.tex#L73) also covers unequal summands by stabilizing their splittings to a common genus. That additional generality is proved in the paper.

## What remains external

Read [the input inventory](INPUTS.md) alongside the theorems. Lean proves implications. In particular, the public theorems take `GeometricInputs`, which asks for a coherent choice of PL data satisfying the displayed laws. No instance of that proposition is constructed. Some laws package several elementary geometric choices into one chart description. The inventory explains those reductions and identifies which details remain at the level of the mathematical argument.

The statements about manifolds, degree, genus, connected sum, rank and limits use concrete definitions in [Spaces.lean](Kirby333/Spaces.lean). The examples choose orientations existentially. The degree condition uses the actual induced map in integral singular homology. The argument uses a single locally injective sheet and the freedom to choose an orientation of the source. It does not assume a realization theorem for maps of degree one.

The project has no added axioms and no admitted proofs. An axiom audit checks the dependencies of the proofs of the implications. It does not establish the mathematical truth or mutual consistency of the hypotheses.

## Reproduce the check

The project pins Lean 4.34.1 and Mathlib commit [d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). With Elan installed, run these commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v Kirby333
```

The last command uses POSIX shell syntax and asks Lean to replay project declarations against their imports. The first command retrieves prebuilt Mathlib artifacts. It can be omitted if the pinned dependencies are already built. [Audit.lean](Audit.lean) walks the declarations in every imported project module, including private helpers. It fails on an axiom outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the dependencies of the main theorems. [Verification log](VERIFICATION.txt)

## Proof map

1. [Basis](Kirby333/Basis.lean) and [Matching](Kirby333/Matching.lean) give a relative Nielsen move and use it to match the end maps while missing a specified point.
2. [Pasting](Kirby333/Pasting.lean), [Pinching](Kirby333/Pinching.lean) and [Blocks](Kirby333/Blocks.lean) build the wedge, fold the double, check the induced maps on both free factors, and create the individual maps with one protected chart.
3. [Product](Kirby333/Product.lean) and [Assembly](Kirby333/Assembly.lean) prove that the intervening products concatenate and assemble any positive number of pieces by induction. The last right cap still carries all the generators.
4. [Paths](Kirby333/Paths.lean) and [Arcs](Kirby333/Arcs.lean) use that cap to prescribe path classes in the point complement, apply general position and homotopy extension, and restore the map near the protected point.
5. [Tube](Kirby333/Tube.lean), [Cone](Kirby333/Cone.lean) and [Filling](Kirby333/Filling.lean) calculate the obstruction on the single outer sphere, extend across a ball and check the hypotheses of the local degree formula.
6. [Rank](Kirby333/Rank.lean), [Spaces](Kirby333/Spaces.lean) and [Results](Kirby333/Results.lean) give the numerical contradiction and the limit. Only the lower estimate uses Grushko's inequality and the covering-space theorem.
