# Verification record

Verification record, 16 December 2026.

All four builds passed, including the all-field existence proof used in the final arithmetic results. All 484 named reports passed. The approximation theorems have an [explicit hardness premise](docs/PARITY.md#cover). The additional [fresh kernel replay](#replay-results) passed for the core library. The separate replay of the full library was interrupted.

## What still needs judgment

- **An external theorem.** The main numerical hardness proof starts from bounded-degree Label Cover at soundness $1/250000$. See [the exact citation and encoding](docs/PARITY.md#cover). Lean checks all subsequent reductions. The alternative paths below each have their own premise. None is needed for the tensor identities or for the arithmetic circuit lower bounds.
- **The scope of the questions.** For odd order the growth rate is proved, with no claim to the optimal constant or the exact three-index value. The expander example concerns a geometric relaxation. The arithmetic clique theorem concerns formal polynomials. The signed-sum theorem has explicit restrictions on the sizes or coefficients of the patterns. The approximation theorem concerns succinct inputs of growing order. The table below gives the quantifiers and the [references](REFERENCES.md) explain the correspondence with the papers.
- **Other drafts.** The weighted neighborhood and rigidity discussion for odd polygons, the partial numerical investigation of tangent configurations, and the separate mass-test complexity theorem were outside this set of answers to problems from the literature. So were the early communication and quantum drafts. The [proof guide](docs/PROOFS.md) identifies the arguments that have Lean counterparts.
- **Independent review.** The kernel checks formal statements. It does not assess novelty or decide which interpretation an author intended. The original work also needs a licensing decision before public distribution.

## What to inspect

These are shortcuts to the main statements. [The full index](docs/THEOREMS.md) prints their types. It also includes intermediate lemmas and definitions. A single open question often corresponds to several reports.

| Question | Audited entry | What the statement covers |
| --- | --- | --- |
| Tomar 10.3 | [Both parts](docs/THEOREMS.md#theorem-oddgraph.conjecture_10_3), [planar MAX](docs/THEOREMS.md#theorem-oddgraph.planar_max), [attainment](docs/THEOREMS.md#theorem-oddgraph.metric_maximum) | Every odd length at least five, every field, and CAT(0) comparison. |
| Tomar §10.2, expanders | [First example](docs/THEOREMS.md#theorem-expanders.counterexample), [unbounded sequence](docs/THEOREMS.md#theorem-expanders.no_constant) | Refutes the two CAT(0) comparisons with Max-Cut SDP. No spectral realization of the cone is assumed or deduced. |
| Zhou 8.3 | [Growth](docs/THEOREMS.md#theorem-wire.odd_growth), [asymptotic order](docs/THEOREMS.md#theorem-wire.theta) | Order of the excess over $m$. The exact three-index value and the best leading constant remain open here. |
| Dawar–Pago–Seppelt 7.7 | [One family](docs/THEOREMS.md#theorem-counting.all_three) | Conditions 2, 3 and 4 hold while condition 1 fails. |
| Rectangular orbit bounds | [Single biclique](docs/THEOREMS.md#theorem-hom.rectangular.onepattern.all_pairs), [binary counting criterion](docs/THEOREMS.md#theorem-hom.rectangular.onepattern.criterion), [rational counting criterion](docs/THEOREMS.md#theorem-hom.rectangular.criterion), [separate bounds](docs/THEOREMS.md#theorem-hom.rectangular.separate_iff), [global criterion](docs/THEOREMS.md#theorem-hom.rectangular.presentation_criterion) | [Counterexample and exact dimension condition](docs/RECTANGLES.md) for the unrestricted reading of the cited statements. |
| Full-size Boolean patterns | [Counting](docs/THEOREMS.md#theorem-hom.inj.saturated.series.logic), [symmetry](docs/THEOREMS.md#theorem-hom.rectangular.classification), [arithmetic upper](docs/THEOREMS.md#theorem-hom.inj.saturated.series.deletions.exact), [arithmetic lower](docs/THEOREMS.md#theorem-results.deletion_hardness) | Bounded type count for the converses, dimension condition for the orbit test, power growth of the deletion number for arithmetic hardness. |
| Subgraph polynomials | [Counting](docs/THEOREMS.md#theorem-hom.inj.family.logic), [square symmetry](docs/THEOREMS.md#theorem-hom.inj.square_orbits), [rectangular circuits](docs/THEOREMS.md#theorem-hom.rectangular.padding.matching), [finite bound](docs/THEOREMS.md#theorem-results.subgraph_lower), [classification](docs/THEOREMS.md#theorem-results.subgraph_classification) | Growing slack for counting, with comparable dimensions for symmetric circuits. A fixed positive power of host size for ordinary arithmetic. |
| Parameterized arithmetic classes | [Separation](docs/THEOREMS.md#theorem-results.vfpt_lt_vw1), [degree restriction](docs/THEOREMS.md#theorem-results.vfptdeg_lt_vwdeg1), [second proof](docs/THEOREMS.md#theorem-results.separation_by_triangles) | Formal polynomials over any field. This leaves Boolean parameterized complexity untouched. |
| Clique estimates | [Colored](docs/THEOREMS.md#theorem-results.robust_clique), [uncolored](docs/THEOREMS.md#theorem-results.uncolored), [explicit parameter](docs/THEOREMS.md#theorem-results.explicit_clique) | Fixed parameter, varying coefficients. The question about sublinear dependence of the exponent on the parameter is separate. |
| Dwivedi–Pago–Seppelt, single patterns | [Classification](docs/THEOREMS.md#theorem-results.single), [symmetric versions](docs/THEOREMS.md#theorem-results.single_orbits) | Characteristic zero, polynomial degree. Covers the three models including the pathwidth and treedepth questions. |
| Dwivedi–Pago–Seppelt, sums | [Five tests](docs/THEOREMS.md#theorem-results.recognition), [unbounded width](docs/THEOREMS.md#theorem-results.no_vp), [literal constant width](docs/THEOREMS.md#theorem-hom.outlook.literal) | Reduced expansions under the displayed conditions. There is no conclusion for all matrix-symmetric polynomials. |
| Zhou 8.6, structured instances | [Equalities](docs/THEOREMS.md#theorem-cubic.girth.exact_value), [relative error](docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.source.numerical), [sublinear error](docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.source.accuracy), [fixed error](docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.source.additive) | Growing order, succinct graph input. Exact identities are unconditional. Hardness follows from bounded-degree Label Cover with the specified word convention. |
| Label Cover encoding | [Source](TensorFrontier/EdgeSource.lean), [alphabet padding](docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.fixed_hard), [edge list to table](docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.source.bounded), [disjointness](docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.disjoint), [time bound](docs/THEOREMS.md#theorem-cubic.hardness.rows.rule.quadratic) | Each record has one projection and two binary vertex names. Two quadratic-time machines compute the degrees, port numbers and pairwise data. |
| Block encoding | [Machine composition](docs/THEOREMS.md#theorem-cubic.hardness.nphard.post), [expansion](docs/THEOREMS.md#theorem-cubic.parity.projection.game.expand_time), [unique answer](docs/THEOREMS.md#theorem-cubic.parity.projection.cover_unique), [padded instances](docs/THEOREMS.md#theorem-cubic.parity.projection.padding) | The same unpadded table supplies all fixed block layouts in polynomial time. |
| Numerical threshold in the cubic construction | [Four queries](docs/THEOREMS.md#theorem-cubic.parity.projection.query_bound), [word map](docs/THEOREMS.md#theorem-cubic.parity.projection.game.translate), [parity premise](docs/THEOREMS.md#theorem-cubic.parity.projection.parity), [regularization](docs/THEOREMS.md#theorem-cubic.parity.bounded.regularize), [wheel existence](docs/THEOREMS.md#theorem-cubic.parity.amp.amplifier), [cut identity](docs/THEOREMS.md#theorem-cubic.parity.form.maximum) | [The deterministic proof](docs/PARITY.md#cover) derives the parity gap with bounded occurrences, proves existence of the variable graphs and counts the exact cut. |
| Alternative sources | [Four-variable parity](docs/THEOREMS.md#theorem-cubic.parity.bounded.numerical), [bounded-degree Max-Cut](docs/THEOREMS.md#theorem-cubic.hardness.paired.deterministic), [additive route](docs/THEOREMS.md#theorem-cubic.hardness.additive.any_additive_error) | Each alternative makes its own premise explicit. |

## Build and axiom checks

| Scope | Local library modules, including roots | Named reports, cumulative | Result |
| --- | ---: | ---: | --- |
| Mathlib only | 350 | 175 | Passed |
| Core | 636 | 451 | Passed |
| Core with plane | 637 | 456 | Passed |
| Full | 640 | 484 | Passed |

The source tree contains **638 proof files** under `TensorFrontier/` plus the two library roots, four audit files and two separate inspection tools. `verify.py` checks the named entries for unexpected axioms, missing reports and duplicates. The only permitted axioms are Lean's `propext`, `Classical.choice` and `Quot.sound`. No paper theorem is declared as a local axiom.

The full [inventory](inventory.py) matched the imported modules to the source files. It checked the axioms of **11,216 local declarations**, including generated declarations and definitions. The [external theorem index](docs/DEPENDENCIES.md) lists 217 named theorem references in the additional libraries reachable from the 484 entries. The separate Mathlib-only build checked 7,010 local declarations without those libraries.

In the core and plane builds, the geometric premise `Flats F` is an ordinary hypothesis in several theorem types. See [the premise](TensorFrontier/FlatInput.lean), [its proof](TensorFrontier/FlatExistence.lean), and [the final statements](TensorFrontier/ArithmeticResults.lean). Axioms and hypotheses are different checks. The approximation reductions have explicit complexity premises. The main numerical theorem starts with bounded-degree Label Cover given as an edge list in a fixed word encoding. The [edge-list proof](TensorFrontier/EdgeBridge.lean) supplies the former input table. The main theorem derives bounded-occurrence parity and proves existence of the twelve-checker wheels. The alternative qualitative version starts with the Max-Cut gap on graphs of maximum degree three. A separate smaller variant assumes existence for six checkers. The sources, machine model and encoding are described in [REFERENCES](REFERENCES.md).

<a id="replay-results"></a>

## Fresh kernel replay

The stock `leanchecker --fresh` passed the expanded Mathlib-only build in 575.6 seconds and the expanded core library in 2,390.5 seconds. The additional full-library replay ended without a completion record. The four build results and the 484 axiom reports above come from the completed verification runs. We make no claim of a successful fresh replay of the entire library.

The focused checker replayed `TensorFrontier.Cubic.Parity.Projection.EdgeList.Source.accuracy` and its logical dependencies from the empty environment in 112.6 seconds. The 66,291 declarations include the proof that converts the ordinary edge list to the table used by the parity test. The conclusion retains the stated Label Cover premise.

The stock checker passed on `TensorFrontier.PlaneExistence` in 20,018.3 seconds. The plane check ran before the final changes to the approximation reduction. We compared the 31 project modules and 7,357 additional modules of its source closure outside the common Lake packages and toolchain. The 7,388 sources and all compiled project files were byte-identical. In 16 upstream files each difference was a single byte in the absolute source path. There were no other differences in the compared `.olean`, `.olean.server` and `.olean.private` files.

Stock toolchain replays of the unchanged `TensorFrontier.WordMachine` module and the 105,507 declarations needed by `OddGraph.conjecture_10_3` passed in 108.3 and 229.4 seconds respectively. The second check used the focused checker.

[replay.py](replay.py) asks Lean's own `leanchecker` to check compiled constants again in a fresh environment. [Lean's replay implementation](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Replay.lean) skips unsafe and partial declarations and checks the logical declarations in a separate pass through the kernel. It shares the same implementation of the logic. It cannot determine whether the definitions capture an author's intent or whether other proofs already exist. Historical priority and the prose arguments still require human review.

## Reference environment

- Debian 12, x86-64, WSL2, Linux filesystem, 31 GiB RAM, 8 GiB swap. Python 3.11.2 and Git 2.39.5.
- Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, and the matching Lake. The nine package revisions were checked against [lake-manifest.json](lake-manifest.json). The tracked Lean sources and project configuration in those package checkouts matched the pins.
- The Mathlib-only build ran in a separate source directory without the three external repositories. Its 175 reports are a subset of the 451 in core. The main verification directory is separate from the development directory. It used local Git mirrors, the same pinned Mathlib package cache and cached extra dependency objects. The commands used `--no-cache-download` and the three local repository flags described in [BUILD](docs/BUILD.md). This run exercised source preparation from pinned Git objects. It did not retest every remote download on a blank machine. The build emits upstream linter warnings.
- The WSL limit on memory mappings was 65,530. An initial attempt with ordinary memory mapping failed for some of the largest imports. No system limits were changed. We resumed the build using the memory-loading options below.

### How the largest imports were handled

The current project proofs were built with the stock Lean toolchain in all four scopes. For part of the large upstream dependency cache we built a local loader at the pinned Lean commit. The only source change wrapped the POSIX memory-mapping block in [`src/library/module.cpp`](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/library/module.cpp) in `if (!olean_fn.ends_with(".ir.sig")) { ... }`. The small compiler signature files then use the existing read-into-memory fallback. The kernel and elaborator were unchanged. No alternate executable is distributed or required to reproduce the proof on a host with sufficient mappings.

We also built an executable with the unmodified source and memory mapping disabled, as recommended in the [upstream technical note](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/README.md#technical-note-mmap). Both local toolchains used the same pinned Lean libraries. We compared sample outputs byte for byte.

| Upstream module in `OAI.Hierarchy` | Comparison with the signature loader | SHA-256 of the compiled module |
| --- | --- | --- |
| `DescentFundedInputTransport` | Stock Lean | `e7254b7d99c6e1c8c6c1d6dfc259d726491a09f6152688f539259bb575abc106` |
| `DescentPhysicalOperandMenu` | Unmodified loader with memory mapping disabled | `8c55452f6aebf8e66ba492ed9467858d740a1270d947127c6de648d41e021429` |

For an additional check, an extracted source distribution was built using the pinned stock compiler with [`--low-maps`](docs/BUILD.md#low-maps). In the first run, all 616 core modules were built again. The full extension used 1,011 modules from that build, reused 17,748 extra objects from the dependency cache and compiled 52 more. Every one of those 52 and all 620 local compiled modules matched the preceding build byte for byte.

After adding the edge-list proof, the stock toolchain checked the 640-module project with all 18,811 upstream objects available. Among the earlier local files only the import list in `TensorFrontier.lean` changed. The other 619 modules and their compiled objects were byte-identical. The complete Mathlib-only build in a separate directory agreed on all 350 of its compiled modules.

We selected 2,296 upstream modules for an extra comparison with stock Lean, using the original build timestamps to include modules compiled after the local loader became available. We obtained 2,273 byte-identical compiled files and observed no differences among the completed comparisons. The check was interrupted before we could compare the other 23. All of these modules were already available in the dependency cache used for the full build.

Two comparisons initially failed because the reduced search path omitted executable compiler code. For `NavigationRootPublication` we retained code from `Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno` and also tested the automatic fallback to the ordinary path. For `DescentNamedOrdinaryCode` we used the ordinary path. The resulting files matched the originals byte for byte. No proof source changed.

## Source distribution

The source checks matched 638 local proof files to the imports from `Full` and 484 reports to the statement index. The 217 external proof references include 188 source locations with line numbers and 29 links to whole files. The [offline guide](docs/BUILD.md#reader) includes the 640 local source files, individual axiom reports, and paths through 8,083 local declarations to those references.

We extracted the joint source archive and checked its internal manifests. All 15 release tests and all 11 manuscript check scripts passed. The 656 build inputs and both generated indexes matched the verified source tree. We regenerated the offline guide and compared it byte for byte.

The SHA-256 fingerprint of the build inputs computed by [bundle.py](bundle.py) is `bb78280b69b1fb20faf458f325d18520a1552cd3aa1eeb4b6267241bcb74e17f`. The [build guide](docs/BUILD.md) explains the fingerprint and the separate checksum manifest inside the archive. The archive includes source code and documentation. It excludes external checkouts, compiled objects, user data and machine-specific logs.
