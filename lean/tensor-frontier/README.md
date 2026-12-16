# TensorFrontier

Lean 4 proofs about asymptotic tensor rank, geometric inequalities, clique polynomials, and the complexity of graph homomorphism sums. This is a research release for independent review. The statements and their hypotheses are the objects to review. Passing the Lean kernel does not establish historical priority or settle whether a particular mathematical model is the one intended by another paper.

- [Verification record](STATUS.md) gives the runs, build scopes and limits.
- [Theorem index](docs/THEOREMS.md) gives the Lean types and links to the declarations.
- [External theorem index](docs/DEPENDENCIES.md) traces references across the project boundary.
- [Offline proof guide](docs/BUILD.md#reader) gives the command for building a searchable copy of the statements, sources, axiom lists and dependency paths.
- [References and scope](REFERENCES.md) matches the statements to specific questions, papers, and upstream proofs.
- [Proof guide](docs/PROOFS.md) explains the constructions and changes from the research drafts.
- [The rectangular case](docs/RECTANGLES.md) gives a short counterexample, two corrected statements, and proofs.
- [The numerical approximation proof](docs/PARITY.md) traces the deterministic reduction from bounded-degree Label Cover through four-variable parity.
- [Build details](docs/BUILD.md) covers dependency pins, memory requirements and reproducibility.
- [Check an individual proof](docs/BUILD.md#individual-checks) describes replaying just the declarations used by that proof in an empty kernel environment.
- [Attributions](THIRD_PARTY.md) explains which files adapt earlier work.

## Tensor geometry

| Question | Statement | Start here |
| --- | --- | --- |
| Tomar, Conjecture 10.3 | Both the metric inequality and the field-independent rank formula hold for the complement of every odd cycle of length at least five. The geometric optimization has the same value. | [Both assertions](TensorFrontier/Tomar.lean) · [Planar statement](TensorFrontier/Planar.lean) · [Rank and optimum](TensorFrontier/OddRank.lean) |
| Tomar, §10.2, expander questions | Both proposed bounds on the CAT(0) relaxation fail. There are connected triangle-free expanders with a fixed positive gap per edge above the Max-Cut semidefinite optimum. | [Cone](TensorFrontier/EquilateralLink.lean) · [Walk identity](TensorFrontier/ThreeSteps.lean) · [Counterexamples](TensorFrontier/ExpanderAnswers.lean) |
| Zhou, Problem 8.3, growth part | For general tensors over any field, the excess of the worst odd-order rank exponent over $m$ has order $1/m$. One threshold works for every field. | [Upper estimate](TensorFrontier/OddUpper.lean) · [Lower estimate](TensorFrontier/OddPlane.lean) · [Conclusion](TensorFrontier/PlaneExistence.lean) |

For $n=2m+1\ge 5$, the odd-cycle complement exponent is

$$
\frac{(n-3)(n+2)^2}{4(n+1)}.
$$

The expander result concerns the geometric upper bound $\kappa$, with no inference that the configuration arises from a spectral point. A first example has 262,144 vertices and degree 511. Throughout the sequence the gap $\kappa(G)-\mathrm{SDP}(G)$ exceeds $|E(G)|/500$ while the ratio of the nontrivial eigenvalue bound to the degree tends to zero.

Over all fields, for every $\varepsilon>0$ and all sufficiently large $m$, the worst-format exponent satisfies

$$
\frac18 \le m\bigl(\sigma_{2m+1}(F)-m\bigr)\le \frac5{16}+\varepsilon.
$$

The exact value of $\sigma_3$ and the optimal leading coefficient are left open. [PowerLimit](TensorFrontier/PowerLimit.lean) connects the infimum in the definitions to the limit of roots of minimum tensor ranks. [GraphLimits](TensorFrontier/GraphLimits.lean) gives limit statements for the two graph constructions.

## Classical complexity

| Question | Statement | Start here |
| --- | --- | --- |
| Dawar, Pago and Seppelt, Conjecture 7.7 | A single family has counting width at most two, rigid symmetric circuits of quadratic size, and unbounded logical vertex cover. This refutes each implication from items 2, 3 or 4 to item 1. | [Counting logic](TensorFrontier/Counting.lean) · [Cover](TensorFrontier/LogicalCover.lean) · [All three](TensorFrontier/RowCounterexample.lean) |
| Symmetric circuits on rectangular matrices | A single biclique homomorphism polynomial per size separates polynomial total symmetric size from bounded counting width even on binary inputs. Measuring the two orbits separately gives an exact treewidth characterization at all aspect ratios. The global criterion works for all families on exactly the comparable schedules. | [Proof and comparison with Dawar, Pago and Seppelt](docs/RECTANGLES.md) · [Single pattern](TensorFrontier/SingleImplications.lean) · [Characterizations](TensorFrontier/RectRepair.lean) |
| Subgraph polynomials with unused positions | When the unused rows and columns both grow, bounded matching number characterizes bounded counting width. For comparable dimensions the same test decides both polynomial gate orbits and polynomial total size for symmetric circuits. On squares the orbit test also covers symmetric branching programs and formulas. When each side leaves at least a fixed positive power of $n+m$ free, bounded matching characterizes polynomial size in the three ordinary arithmetic models and their degree-component border versions. | [Counting](TensorFrontier/SubgraphLogic.lean) · [Rectangles](TensorFrontier/RectSubgraphs.lean) · [Squares](TensorFrontier/SubgraphOrbits.lean) · [Arithmetic](TensorFrontier/SubgraphClassification.lean) |
| Full-size patterns, including isolated positions | With a bounded number of distinct rows in the Boolean pattern matrix, bounded counting width is equivalent to boundedly many row and column deletions leaving dependence on one coordinate. For comparable dimensions this also characterizes polynomial symmetric circuit size and gate orbits. | [Deletion measure](TensorFrontier/MatrixDeletion.lean) · [Counting](TensorFrontier/DeletionLogic.lean) · [Symmetry](TensorFrontier/RectClassification.lean) · [Arithmetic](TensorFrontier/DeletionArithmetic.lean) |
| Parameterized arithmetic complexity | $\mathsf{VFPT}\subsetneq\mathsf{VW}[1]$ and the analogous degree-restricted containment over every field. There are two proofs of the circuit obstruction. | [Classes](TensorFrontier/Parameterized.lean) · [Separation](TensorFrontier/Separation.lean) · [Explicit parameter](TensorFrontier/ExplicitClique.lean) |
| Robust clique lower bounds | At fixed $k\ge r\ge 2$ the exponent for support of size at least $q^h$ is at least $h/\sqrt{8\lceil k/r\rceil}$. The coefficients can change arbitrarily with $q$. This includes degree-component border circuits, colored cliques and an uncolored version. | [Colored](TensorFrontier/RobustClique.lean) · [Uncolored](TensorFrontier/OrdinaryClique.lean) |
| Dwivedi, Pago and Seppelt, single patterns | In characteristic zero, bounded treewidth, pathwidth and treedepth characterize polynomial-size circuits, algebraic branching programs and formulas respectively. This includes the corresponding border and symmetric versions. There is no monotonicity hypothesis. | [Single patterns](TensorFrontier/Single.lean) · [Symmetry](TensorFrontier/Outlook.lean) |
| Dwivedi, Pago and Seppelt, signed sums | The same tests apply to reduced sums of polynomially many patterns with at most $n$ vertices in total **per pattern**, on an $n\times n$ matrix. The maximum width over the nonzero terms controls the family. There is a second regime with fixed fractional slack on both sides. | [Definitions](TensorFrontier/Signed.lean) · [Main proof](TensorFrontier/Classification.lean) · [Symmetry](TensorFrontier/RigidSymmetry.lean) |
| Succinct tensor approximation | A local transformation on cubic graphs gives a simple triangle-free cubic graph with exponent $30n+\operatorname{MaxCut}(G)$. A second construction allows any fixed girth. The transfer covers seven separate objectives with a positive relative tolerance and with arbitrary prescribed sublinear additive error. | [Equalities](TensorFrontier/CubicRanks.lean) · [Fixed girth](TensorFrontier/PlugGap.lean) · [Hardness theorem](TensorFrontier/EdgeAccuracy.lean) · [Error bound](docs/PARITY.md#errors) |

Here **comparable** means that for some fixed $p,H$, whenever both dimensions are at least $H$ one has $n+m\le \min(n,m)^p$. Shapes such as $n\times n^{100}$ are allowed. The qualifications about unrestricted aspect ratios in [the rectangular case](docs/RECTANGLES.md) concern the joint quantifiers of the cited statements.

For the subgraph tests with unused positions the pattern fits the host, has no isolated vertices and is simple. One may multiply the sum over injections by any nonzero scalar. Counting uses rational inputs and permits nonzero rational normalization. The arithmetic and orbit tests use characteristic zero. The square-host orbit test also allows repeated edges. The matching condition means that there is a uniform bound on the number of pairwise vertex-disjoint edges in the patterns. The counterexample to Conjecture 7.7 uses every column, so the unused-position hypotheses are essential to the scope of these theorems.

For full-size Boolean patterns bounded deletion gives polynomial-size formulas over any infinite field, and gives a rigid polynomial-size symmetric circuit even for incomparable dimensions. With bounded type count in characteristic zero, deletion growing at least as a fixed positive power of $n+m$ along a subsequence rules out all three ordinary models and their degree-component border versions. The case of unbounded deletion growing more slowly than every power is outside this arithmetic lower bound.

The arithmetic conclusions with the spectral existence proof supplied are collected in [ArithmeticResults](TensorFrontier/ArithmeticResults.lean). The single-pattern and signed statements assume polynomial degree. Width in the symmetric model measures the largest gate orbit. A bound on the total size of a symmetric circuit is a different requirement.

[Recognition](TensorFrontier/Recognition.lean) assembles the five tests. In addition to the two size regimes, it permits patterns of unrestricted order if the coefficients at each host size have no nonzero relation with nonnegative integer coefficients. Positive real coefficients are an example. The [full statement](TensorFrontier/ArithmeticResults.lean) spells out all three alternative hypotheses.

For the ordinary clique polynomial with vertex and edge variables, an integer exponent $b\ge 0$ can be defeated by the explicit choice $k=4(b+1)^2$. For every fixed natural $a$, sufficiently large $n$ rules out size $a n^b$, even for arbitrary nonzero weights on the $k$-subsets. All clique statements concern **formal arithmetic polynomials**. Boolean clique detection and the possible sublinearity of the arithmetic clique exponent as a function of $k$ remain outside the conclusions.

The printed last question on page 14 of Dwivedi, Pago and Seppelt uses $\Omega(1)$. [Outlook](TensorFrontier/Outlook.lean) gives a literal example of treewidth exactly one and exactly $n$ vertices for $n\ge 2$. For the unbounded-width interpretation the answer is negative in the two volume regimes above. The results do not cover arbitrary constant multiples of $n$, both sides separately allowed to fill $n$ positions, or all matrix-symmetric polynomials.

The cubic results concern **growing order and a graph description**. The graph and rank identities are unconditional. For computational hardness, [EdgeAccuracy](TensorFrontier/EdgeAccuracy.lean) starts with the published [bounded-degree Label Cover theorem](docs/PARITY.md#cover) in a two-stack word model. The [source](TensorFrontier/EdgeSource.lean) is a list of projections and binary endpoint names with a size header. Lean checks the conversion of unequal label sets to a common set and [computes the edge-pair table](TensorFrontier/EdgeBridge.lean). It proves the expansion to fixed blocks, the four-query test, the occurrence bound, [existence of the auxiliary graphs](TensorFrontier/Amplifier.lean), the exact cut formula, the polynomial-time maps and the final comparisons. The relative tolerance is $10^{-4}$ for triangle-free cubic graphs and a positive constant depending on the girth requirement in the second construction. [ProjectionAccuracy](TensorFrontier/ProjectionAccuracy.lean) allows the larger of that tolerance times the true value and any specified additive error sublinear in the order of the graph. This includes every fixed additive error.

There are alternative sources. [ParityHardness](TensorFrontier/ParityHardness.lean) can start from the bounded-occurrence consequence of Håstad’s four-query test directly. [SubcubicHardness](TensorFrontier/SubcubicHardness.lean) and [AbsoluteError](TensorFrontier/AbsoluteError.lean) use the published Max-Cut gap on graphs with degrees one through three. [FixedGap](TensorFrontier/FixedGap.lean) works from any positive constant gap on regular cubic graphs. [CubicHardness](TensorFrontier/CubicHardness.lean) and [RandomReduction](TensorFrontier/RandomReduction.lean) distinguish deterministic and randomized source hypotheses. See [References](REFERENCES.md) for the exact external statements and conventions.

## Verification

Use Python 3.10 or later, Git, and [elan](https://github.com/leanprover/elan) with the pinned Lean 4.34.1 toolchain. Work from this directory on a Linux filesystem. For the complete build, read [Build details](docs/BUILD.md) first. The largest import closures require substantial resources. For Linux or WSL with a file mapping limit near 65,530, see [the stock toolchain option](docs/BUILD.md#low-maps) before running the full build.

```sh
python3 -B verify.py --mathlib-only
python3 -B verify.py
python3 -B verify.py --plane
python3 -B verify.py --full
```

Choose one command. For a small first check, `--mathlib-only` uses Lean, Mathlib and Mathlib's dependencies. It skips the three additional repositories. Its 175 reports are a subset of the core reports. Larger scopes include the smaller results. Every command checks the indicated modules and verifies `#print axioms` reports. You can point the scripts to existing local Git repositories and a prepopulated Mathlib cache. See `python3 -B verify.py --help`.

| Scope | Includes | Audit |
| --- | --- | --- |
| Mathlib only | 350 modules including the metric part of the odd-cycle conjecture, both expander counterexamples, the counting-width counterexamples, matching and deletion criteria, graph constructions, the conversion from edge lists, the four-query test and tensor-power limits. The full rank and complexity conclusions require larger scopes. | [AuditMathlib.lean](AuditMathlib.lean) |
| Core | [TensorFrontier.lean](TensorFrontier.lean), including the full odd-cycle complement result, the simultaneous counting and circuit counterexample, the characterization on rectangles and the cubic reduction. Specific arithmetic statements take `Flats F` as an explicit hypothesis. | [Audit.lean](Audit.lean) |
| Plane | Core plus the all-field spectral plane, discharging the remaining input for the odd-order growth theorem. | [AuditPlane.lean](AuditPlane.lean) |
| Full | Plane plus the existence proof in arbitrary dimension and its arithmetic consequences. | [AuditFull.lean](AuditFull.lean) |

The only permitted axioms in the automated reports are `propext`, `Classical.choice` and `Quot.sound`. A theorem with a hypothesis can have a clean axiom report. Inspect the statement as well as the report. In particular [FlatInput](TensorFrontier/FlatInput.lean) defines the hypothesis and [FlatExistence](TensorFrontier/FlatExistence.lean) supplies its proof in the complete build.

## Scope of the release

The project concentrates on problems from the literature and the mathematical dependencies needed to state and prove the answers. It includes some stronger variants and intermediate results. It is not a formalization of every claim in the exploratory manuscripts. The [proof guide](docs/PROOFS.md) identifies significant differences. Before redistribution, review [third-party notices](THIRD_PARTY.md) and choose licensing terms for the original contributions.
