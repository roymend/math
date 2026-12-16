# Concordance of the papers and formal results

[Collected papers](Tensor-Geometry-and-Classical-Complexity.pdf) · [Overview](README.md) · [All Lean types](../../lean/tensor-frontier/docs/THEOREMS.md) · [Verification record](../../lean/tensor-frontier/STATUS.md)

Each of the 484 audited entries appears once below. A group points to the part of an argument where those entries are used or proved. Some entries are definitions, intermediate steps, or variants under different hypotheses. A single paper theorem often combines several of them. The notes explain the translation between the two presentations. Each name omits the common `TensorFrontier.` prefix.

Click an entry for the printed Lean type, or follow the source link directly. The article page numbers restart at 1. For an offline search of names, proof notes and types, open `proof-index.html` in a browser.

| Paper | Main topic | Audited entries |
| :--- | :--- | ---: |
| [I](#paper-1) | Spectral prices for wires, stars and shared labels | 14 |
| [II](#paper-2) | A polygon inequality and the rank of odd cycle complements | 18 |
| [III](#paper-3) | A cone obstruction to the semidefinite bound for graph prices | 16 |
| [IV](#paper-4) | The excess in odd-order asymptotic tensor rank | 12 |
| [V](#paper-5) | Weighted state sums and coefficient limits in three arithmetic models | 7 |
| [VI](#paper-6) | Arithmetic lower bounds for clique polynomials with missing terms | 58 |
| [VII](#paper-7) | Short graph witnesses for arithmetic width | 19 |
| [VIII](#paper-8) | Width and cancellation in homomorphism polynomials | 41 |
| [IX](#paper-9) | Gate orbits, rigid circuits and width on square matrices | 40 |
| [X](#paper-10) | When gate orbits characterize treewidth on rectangular matrices | 21 |
| [XI](#paper-11) | A two-variable counterexample to the logical vertex cover conjecture | 15 |
| [XII](#paper-12) | Matching number and injective polynomials with unused positions | 32 |
| [XIII](#paper-13) | Deleting rows and columns in full-size subgraph polynomials | 18 |
| [XIV](#paper-14) | Cubic graph tensors with seven equal objectives | 43 |
| [XV](#paper-15) | Transferring cut gaps to succinct graph tensor problems | 64 |
| [XVI](#paper-16) | From four-bit parity to sharp cut values on cubic networks | 24 |
| [XVII](#paper-17) | From bounded-degree projection games to cubic graph tensors | 42 |

<a id="paper-1"></a>

## I · Spectral prices for wires, stars and shared labels

[Article](../../tensor-geometry/papers/01-spectral-prices.pdf) · [LaTeX](../../tensor-geometry/papers/01-spectral-prices.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### I.1 · Lemma 2.1

[Page 2](../../tensor-geometry/papers/01-spectral-prices.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/01-spectral-prices.tex#L141)

Submultiplicativity and both limits for nonzero coefficient arrays with grouped tensor powers.

- [`ArrayTensor.power_add_rank`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-arraytensor.power_add_rank) · [PowerLimit.lean, line 19](../../lean/tensor-frontier/TensorFrontier/PowerLimit.lean#L19)
- [`ArrayTensor.tendsto_log_rank`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-arraytensor.tendsto_log_rank) · [PowerLimit.lean, line 72](../../lean/tensor-frontier/TensorFrontier/PowerLimit.lean#L72)
- [`ArrayTensor.tendsto_rank_root`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-arraytensor.tendsto_rank_root) · [PowerLimit.lean, line 100](../../lean/tensor-frontier/TensorFrontier/PowerLimit.lean#L100)

### I.2 · Proposition 2.2

[Page 3](../../tensor-geometry/papers/01-spectral-prices.pdf#page=3) · [LaTeX](../../tensor-geometry/papers/01-spectral-prices.tex#L231)

The complete-graph upper bound supplies the grouped inequality. At a maximizing spectral point, the graph exponent equals the sum over unordered edges.

- [`GraphPrice.clique_bound`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-graphprice.clique_bound) · [Complete.lean, line 80](../../lean/tensor-frontier/TensorFrontier/Complete.lean#L80)
- [`GraphPrice.graph_max`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-graphprice.graph_max) · [WireScore.lean, line 62](../../lean/tensor-frontier/TensorFrontier/WireScore.lean#L62)

### I.3 · Equation 2.4

[Page 3](../../tensor-geometry/papers/01-spectral-prices.pdf#page=3) · [LaTeX](../../tensor-geometry/papers/01-spectral-prices.tex#L237)

The homogeneous inequality holds for every nonnegative vector, including a vector of zero total mass.

- [`GraphPrice.actual_mass`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-graphprice.actual_mass) · [ActualMass.lean, line 81](../../lean/tensor-frontier/TensorFrontier/ActualMass.lean#L81)

### I.4 · Equation 3.2

[Page 4](../../tensor-geometry/papers/01-spectral-prices.pdf#page=4) · [LaTeX](../../tensor-geometry/papers/01-spectral-prices.tex#L302)

An auxiliary old site affects the normalization and the distances, but contributes no spoke. The new realization can depend on the configuration.

- [`Format.cheap_star`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-format.cheap_star) · [CheapStar.lean, line 33](../../lean/tensor-frontier/TensorFrontier/CheapStar.lean#L33)

### I.5 · Lemma 3.2

[Page 4](../../tensor-geometry/papers/01-spectral-prices.pdf#page=4) · [LaTeX](../../tensor-geometry/papers/01-spectral-prices.tex#L328)

All old log values are preserved. The upper bound on the new generator follows from bounds for every tensor power.

- [`Format.extension`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-format.extension) · [CostExtension.lean, line 55](../../lean/tensor-frontier/TensorFrontier/CostExtension.lean#L55)

### I.6 · Proposition 4.1

[Page 6](../../tensor-geometry/papers/01-spectral-prices.pdf#page=6) · [LaTeX](../../tensor-geometry/papers/01-spectral-prices.tex#L415)

Controlled copying and direct-sum endpoints are proved for infinite fields in every characteristic.

- [`State.copy_law`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-state.copy_law) · [CopyProof.lean, line 19](../../lean/tensor-frontier/TensorFrontier/CopyProof.lean#L19)

### I.7 · Theorem 4.2

[Page 7](../../tensor-geometry/papers/01-spectral-prices.pdf#page=7) · [LaTeX](../../tensor-geometry/papers/01-spectral-prices.tex#L486)

Each letter must give a nonzero slice. The minimum in the paper is equivalent to using any common lower bound on the slice prices.

- [`State.shared_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-state.shared_lower) · [Copy.lean, line 67](../../lean/tensor-frontier/TensorFrontier/Copy.lean#L67)

### I.8 · Corollary 5.1

[Page 7](../../tensor-geometry/papers/01-spectral-prices.pdf#page=7) · [LaTeX](../../tensor-geometry/papers/01-spectral-prices.tex#L524)

The public existence theorems supply homogeneous flats. Apply the copying result over the algebraic closure. The cost is the sum of log alphabet sizes over both ends of every pair.

- [`State.all_flats`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-state.all_flats) · [FlatExistence.lean, line 14](../../lean/tensor-frontier/TensorFrontier/FlatExistence.lean#L14)
- [`State.euclidean_of_flats`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-state.euclidean_of_flats) · [CopyProof.lean, line 36](../../lean/tensor-frontier/TensorFrontier/CopyProof.lean#L36)
- [`State.flats`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-state.flats) · [FlatExistence.lean, line 11](../../lean/tensor-frontier/TensorFrontier/FlatExistence.lean#L11)
- [`State.full_price`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-state.full_price) · [FullSupport.lean, line 68](../../lean/tensor-frontier/TensorFrontier/FullSupport.lean#L68)

<a id="paper-2"></a>

## II · A polygon inequality and the rank of odd cycle complements

[Article](../../tensor-geometry/papers/02-odd-cycle-complements.pdf) · [LaTeX](../../tensor-geometry/papers/02-odd-cycle-complements.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### II.1 · Theorem 1.1

[Page 1](../../tensor-geometry/papers/02-odd-cycle-complements.pdf#page=1) · [LaTeX](../../tensor-geometry/papers/02-odd-cycle-complements.tex#L106)

Periodic lists, repeated points and Euclidean specialization. The ordered energy in the proof equals twice the unordered pair sum.

- [`OddGraph.planar_max`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.planar_max) · [Planar.lean, line 49](../../lean/tensor-frontier/TensorFrontier/Planar.lean#L49)
- [`OddGraph.point_selection`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.point_selection) · [Planar.lean, line 36](../../lean/tensor-frontier/TensorFrontier/Planar.lean#L36)
- [`Polygon.conjecture_10_3_metric`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-polygon.conjecture_10_3_metric) · [AllPolygon.lean, line 62](../../lean/tensor-frontier/TensorFrontier/AllPolygon.lean#L62)
- [`Polygon.max_m`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-polygon.max_m) · [AllPolygon.lean, line 55](../../lean/tensor-frontier/TensorFrontier/AllPolygon.lean#L55)
- [`Polygon.selection_all`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-polygon.selection_all) · [AllPolygon.lean, line 30](../../lean/tensor-frontier/TensorFrontier/AllPolygon.lean#L30)
- [`inner_cat_zero`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-inner_cat_zero) · [InnerMetric.lean, line 24](../../lean/tensor-frontier/TensorFrontier/InnerMetric.lean#L24)

### II.2 · Theorem 1.2

[Page 2](../../tensor-geometry/papers/02-odd-cycle-complements.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/02-odd-cycle-complements.tex#L132)

The geometric value, exponent for every field and alphabet size at least two, and the normalized logarithmic limit for actual ranks. The proof covers every odd n ≥ 5.

- [`OddGraph.conjecture_10_3`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.conjecture_10_3) · [Tomar.lean, line 73](../../lean/tensor-frontier/TensorFrontier/Tomar.lean#L73)
- [`OddGraph.conjecture_10_3_kappa`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.conjecture_10_3_kappa) · [OddRank.lean, line 67](../../lean/tensor-frontier/TensorFrontier/OddRank.lean#L67)
- [`OddGraph.conjecture_10_3_rank`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.conjecture_10_3_rank) · [OddRank.lean, line 62](../../lean/tensor-frontier/TensorFrontier/OddRank.lean#L62)
- [`OddGraph.limit`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.limit) · [GraphLimits.lean, line 16](../../lean/tensor-frontier/TensorFrontier/GraphLimits.lean#L16)

### II.3 · Section 2

[Page 2](../../tensor-geometry/papers/02-odd-cycle-complements.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/02-odd-cycle-complements.tex#L153)

Realization of the maximizing point gives a table with mass bound one. The geometric relaxation also admits a constant list convention.

- [`OddGraph.realization`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.realization) · [OddRank.lean, line 29](../../lean/tensor-frontier/TensorFrontier/OddRank.lean#L29)
- [`OddGraph.spectral_upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.spectral_upper) · [OddRank.lean, line 40](../../lean/tensor-frontier/TensorFrontier/OddRank.lean#L40)

### II.4 · Section 2.1

[Page 2](../../tensor-geometry/papers/02-odd-cycle-complements.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/02-odd-cycle-complements.tex#L155)

The compact simplex gives attainment. Homogeneous mass ratios have exactly the same range.

- [`OddGraph.maximum`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.maximum) · [ProbabilityMass.lean, line 71](../../lean/tensor-frontier/TensorFrontier/ProbabilityMass.lean#L71)
- [`OddGraph.metric_maximum`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.metric_maximum) · [Tomar.lean, line 62](../../lean/tensor-frontier/TensorFrontier/Tomar.lean#L62)
- [`OddGraph.values_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.values_eq) · [ProbabilityMass.lean, line 62](../../lean/tensor-frontier/TensorFrontier/ProbabilityMass.lean#L62)

### II.5 · Equation 2.1

[Page 2](../../tensor-geometry/papers/02-odd-cycle-complements.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/02-odd-cycle-complements.tex#L164)

The distinguished vertex receives the smaller weight. A candidate need only certify the inequality.

- [`OddGraph.candidate_value`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.candidate_value) · [Tomar.lean, line 28](../../lean/tensor-frontier/TensorFrontier/Tomar.lean#L28)
- [`OddGraph.certificate`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.certificate) · [Tomar.lean, line 40](../../lean/tensor-frontier/TensorFrontier/Tomar.lean#L40)

### II.6 · Section 2.2

[Page 2](../../tensor-geometry/papers/02-odd-cycle-complements.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/02-odd-cycle-complements.tex#L186)

The fixed-power three-block restriction gives sides N^(m+1), N, N with N=d^(s(m−1)).

- [`OddGraph.lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-oddgraph.lower) · [RectangleBound.lean, line 18](../../lean/tensor-frontier/TensorFrontier/RectangleBound.lean#L18)

<a id="paper-3"></a>

## III · A cone obstruction to the semidefinite bound for graph prices

[Article](../../tensor-geometry/papers/03-expander-prices.pdf) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### III.1 · Theorem 1.1

[Page 1](../../tensor-geometry/papers/03-expander-prices.pdf#page=1) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex#L115)

Connected regular family, explicit first instance and all constants in the uniform obstruction.

- [`Expanders.Curve.family`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.curve.family) · [ExpanderGraph.lean, line 93](../../lean/tensor-frontier/TensorFrontier/ExpanderGraph.lean#L93)
- [`Expanders.bounds`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.bounds) · [ExpanderAnswers.lean, line 25](../../lean/tensor-frontier/TensorFrontier/ExpanderAnswers.lean#L25)
- [`Expanders.counterexample`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.counterexample) · [ExpanderAnswers.lean, line 46](../../lean/tensor-frontier/TensorFrontier/ExpanderAnswers.lean#L46)
- [`Expanders.gap`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.gap) · [ExpanderAnswers.lean, line 39](../../lean/tensor-frontier/TensorFrontier/ExpanderAnswers.lean#L39)
- [`Expanders.no_constant`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.no_constant) · [ExpanderAnswers.lean, line 59](../../lean/tensor-frontier/TensorFrontier/ExpanderAnswers.lean#L59)

### III.2 · Lemma 2.1

[Page 2](../../tensor-geometry/papers/03-expander-prices.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex#L139)

Only the two-distance realization on unit rays is asserted.

- [`Angles.realize`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-angles.realize) · [EquilateralLink.lean, line 91](../../lean/tensor-frontier/TensorFrontier/EquilateralLink.lean#L91)

### III.3 · Proposition 2.2

[Page 2](../../tensor-geometry/papers/03-expander-prices.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex#L152)

The triangle-free quadratic inequality and the resulting geometric lower bound.

- [`Expanders.clique_quadratic`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.clique_quadratic) · [TriangleMass.lean, line 33](../../lean/tensor-frontier/TensorFrontier/TriangleMass.lean#L33)
- [`Expanders.cone_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.cone_lower) · [TriangleMass.lean, line 104](../../lean/tensor-frontier/TensorFrontier/TriangleMass.lean#L104)

### III.4 · Lemma 3.1

[Page 2](../../tensor-geometry/papers/03-expander-prices.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex#L192)

Short routes on the equilateral link, including joints and the cap.

- [`Angles.short_span`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-angles.short_span) · [EquilateralLink.lean, line 43](../../lean/tensor-frontier/TensorFrontier/EquilateralLink.lean#L43)

### III.5 · Section 3.1

[Page 3](../../tensor-geometry/papers/03-expander-prices.pdf#page=3) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex#L246)

Angle addition including antipodes gives squared-distance comparison by a planar resultant.

- [`Angles.Cone.cat`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-angles.cone.cat) · [ComparisonCone.lean, line 128](../../lean/tensor-frontier/TensorFrontier/ComparisonCone.lean#L128)

### III.6 · Lemma 3.2

[Page 3](../../tensor-geometry/papers/03-expander-prices.pdf#page=3) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex#L278)

Derive the metric and comparison on every subsegment.

- [`ComparisonSpace.cat0`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-comparisonspace.cat0) · [ComparisonSpace.lean, line 133](../../lean/tensor-frontier/TensorFrontier/ComparisonSpace.lean#L133)

### III.7 · Lemma 4.1

[Page 4](../../tensor-geometry/papers/03-expander-prices.pdf#page=4) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex#L311)

Field hypotheses and all fibers give the looped walk identity.

- [`Expanders.Curve.fibers`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.curve.fibers) · [CubicFibers.lean, line 85](../../lean/tensor-frontier/TensorFrontier/CubicFibers.lean#L85)
- [`Expanders.Curve.walk`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.curve.walk) · [ThreeSteps.lean, line 51](../../lean/tensor-frontier/TensorFrontier/ThreeSteps.lean#L51)

### III.8 · Lemma 4.2

[Page 4](../../tensor-geometry/papers/03-expander-prices.pdf#page=4) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex#L334)

Independent roles of a nonzero constant term and a positive square root.

- [`Expanders.walkIdentity.connected`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.walkidentity.connected) · [ExpanderGraph.lean, line 28](../../lean/tensor-frontier/TensorFrontier/ExpanderGraph.lean#L28)
- [`Expanders.walkIdentity.expand`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.walkidentity.expand) · [WalkPolynomial.lean, line 71](../../lean/tensor-frontier/TensorFrontier/WalkPolynomial.lean#L71)

### III.9 · Proposition 4.3

[Page 4](../../tensor-geometry/papers/03-expander-prices.pdf#page=4) · [LaTeX](../../tensor-geometry/papers/03-expander-prices.tex#L354)

Coordinatewise estimate in every positive finite dimension.

- [`Expanders.expansion.sdp_bound`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-expanders.expansion.sdp_bound) · [ExpanderSDP.lean, line 68](../../lean/tensor-frontier/TensorFrontier/ExpanderSDP.lean#L68)

<a id="paper-4"></a>

## IV · The excess in odd-order asymptotic tensor rank

[Article](../../tensor-geometry/papers/04-odd-order-tensors.pdf) · [LaTeX](../../tensor-geometry/papers/04-odd-order-tensors.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### IV.1 · Theorem 1.1

[Page 1](../../tensor-geometry/papers/04-odd-order-tensors.pdf#page=1) · [LaTeX](../../tensor-geometry/papers/04-odd-order-tensors.tex#L100)

The uniform upper and lower estimates imply the order statement including its field quantifiers.

- [`Wire.odd_growth`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-wire.odd_growth) · [PlaneExistence.lean, line 21](../../lean/tensor-frontier/TensorFrontier/PlaneExistence.lean#L21)
- [`Wire.problem_8_3`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-wire.problem_8_3) · [PlaneExistence.lean, line 29](../../lean/tensor-frontier/TensorFrontier/PlaneExistence.lean#L29)
- [`Wire.theta`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-wire.theta) · [PlaneExistence.lean, line 43](../../lean/tensor-frontier/TensorFrontier/PlaneExistence.lean#L43)

### IV.2 · Proposition 2.1

[Page 2](../../tensor-geometry/papers/04-odd-order-tensors.pdf#page=2) · [LaTeX](../../tensor-geometry/papers/04-odd-order-tensors.tex#L132)

Simultaneous star, mass and shared-bit tests for one maximizing point.

- [`GraphPrice.actual_tests`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-graphprice.actual_tests) · [ActualTests.lean, line 54](../../lean/tensor-frontier/TensorFrontier/ActualTests.lean#L54)
- [`GraphPrice.exponent_star`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-graphprice.exponent_star) · [OddUpper.lean, line 40](../../lean/tensor-frontier/TensorFrontier/OddUpper.lean#L40)

### IV.3 · Lemma 3.1

[Page 3](../../tensor-geometry/papers/04-odd-order-tensors.pdf#page=3) · [LaTeX](../../tensor-geometry/papers/04-odd-order-tensors.tex#L197)

Rescale at the projection, then contract into one flat sector for each orientation.

- [`Sector.foot`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-sector.foot) · [FootTest.lean, line 65](../../lean/tensor-frontier/TensorFrontier/FootTest.lean#L65)

### IV.4 · Section 4

[Page 4](../../tensor-geometry/papers/04-odd-order-tensors.pdf#page=4) · [LaTeX](../../tensor-geometry/papers/04-odd-order-tensors.tex#L309)

Explicit field-independent choice of parameters gives the scaled upper estimate.

- [`Wire.uniform_upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-wire.uniform_upper) · [OddUpper.lean, line 77](../../lean/tensor-frontier/TensorFrontier/OddUpper.lean#L77)

### IV.5 · Section 5

[Page 5](../../tensor-geometry/papers/04-odd-order-tensors.pdf#page=5) · [LaTeX](../../tensor-geometry/papers/04-odd-order-tensors.tex#L373)

Plane hypothesis supporting the triangle bound and the imported all-field instance.

- [`Format.triangle_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-format.triangle_lower) · [OddPlane.lean, line 42](../../lean/tensor-frontier/TensorFrontier/OddPlane.lean#L42)
- [`Wire.growth_of_plane`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-wire.growth_of_plane) · [OddPlane.lean, line 66](../../lean/tensor-frontier/TensorFrontier/OddPlane.lean#L66)
- [`Wire.lower_every_field`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-wire.lower_every_field) · [PlaneExistence.lean, line 17](../../lean/tensor-frontier/TensorFrontier/PlaneExistence.lean#L17)
- [`Wire.plane`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-wire.plane) · [PlaneExistence.lean, line 14](../../lean/tensor-frontier/TensorFrontier/PlaneExistence.lean#L14)

### IV.6 · Lemma 5.1

[Page 5](../../tensor-geometry/papers/04-odd-order-tensors.pdf#page=5) · [LaTeX](../../tensor-geometry/papers/04-odd-order-tensors.tex#L379)

The four prescribed distances force the median lower bound in the extension.

- [`Format.median_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-format.median_lower) · [MedianLower.lean, line 60](../../lean/tensor-frontier/TensorFrontier/MedianLower.lean#L60)

<a id="paper-5"></a>

## V · Weighted state sums and coefficient limits in three arithmetic models

[Article](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.pdf) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### V.1 · Theorem 1.1

[Page 1](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.pdf#page=1) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.tex#L115)

All coefficients of full equality support. The fixed split grid, binary tree and path have subcubic arity.

- [`State.witnesses`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-state.witnesses) · [Witness.lean, line 81](../../lean/tensor-frontier/TensorFrontier/Witness.lean#L81)

### V.2 · Lemma 2.1

[Page 2](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.pdf#page=2) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.tex#L194)

Construction rules and ABP accumulator. The circuit comparison includes variable-count overhead.

- [`Build.asModel`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-build.asmodel) · [ModelComparison.lean, line 63](../../lean/tensor-frontier/TensorFrontier/ModelComparison.lean#L63)
- [`Model.border.circuit`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-model.border.circuit) · [ModelComparison.lean, line 73](../../lean/tensor-frontier/TensorFrontier/ModelComparison.lean#L73)
- [`Model.realize`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-model.realize) · [Simulate.lean, line 35](../../lean/tensor-frontier/TensorFrontier/Simulate.lean#L35)

### V.3 · Proposition 2.2

[Page 3](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.pdf#page=3) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/05-weighted-state-sums.tex#L239)

Closure transport with the exact component, substitution and simulation costs.

- [`Model.assemble`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-model.assemble) · [ClosedSum.lean, line 95](../../lean/tensor-frontier/TensorFrontier/ClosedSum.lean#L95)
- [`Model.border.homogeneous`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-model.border.homogeneous) · [Components.lean, line 31](../../lean/tensor-frontier/TensorFrontier/Components.lean#L31)
- [`Model.through.transfer`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-model.through.transfer) · [Transfer.lean, line 72](../../lean/tensor-frontier/TensorFrontier/Transfer.lean#L72)

<a id="paper-6"></a>

## VI · Arithmetic lower bounds for clique polynomials with missing terms

[Article](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### VI.1 · Theorem 1.1

[Page 1](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=1) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L128)

Uniform colored degree border and exact bounds for fixed k, r, positive h and nonnegative b strictly below the rate.

- [`Results.robust_clique`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.robust_clique) · [ArithmeticResults.lean, line 27](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L27)
- [`Robust.Lower.exact`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.lower.exact) · [RobustClique.lean, line 56](../../lean/tensor-frontier/TensorFrontier/RobustClique.lean#L56)
- [`Robust.full_support`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.full_support) · [RobustClique.lean, line 68](../../lean/tensor-frontier/TensorFrontier/RobustClique.lean#L68)
- [`Robust.robust`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.robust) · [RobustClique.lean, line 41](../../lean/tensor-frontier/TensorFrontier/RobustClique.lean#L41)

### VI.2 · Theorem 1.2

[Page 2](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=2) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L138)

Arbitrary constant support loss. Graph projection with vertex variables uses the higher homogeneous degree.

- [`Rainbow.forget_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.forget_eq) · [EdgeProjection.lean, line 49](../../lean/tensor-frontier/TensorFrontier/EdgeProjection.lean#L49)
- [`Rainbow.uncolored`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.uncolored) · [ColorCost.lean, line 72](../../lean/tensor-frontier/TensorFrontier/ColorCost.lean#L72)
- [`Rainbow.vertex_edge`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.vertex_edge) · [OrdinaryClique.lean, line 31](../../lean/tensor-frontier/TensorFrontier/OrdinaryClique.lean#L31)
- [`Results.uncolored`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.uncolored) · [ArithmeticResults.lean, line 32](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L32)
- [`Results.vertex_edge`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.vertex_edge) · [ArithmeticResults.lean, line 37](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L37)

### VI.3 · Corollary 1.3

[Page 2](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=2) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L145)

All-support exact and degree border consequences. Even graph rate and explicit parameter 4(b+1)².

- [`Rainbow.even_rate`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.even_rate) · [ExplicitClique.lean, line 17](../../lean/tensor-frontier/TensorFrontier/ExplicitClique.lean#L17)
- [`Rainbow.explicit`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.explicit) · [ExplicitClique.lean, line 38](../../lean/tensor-frontier/TensorFrontier/ExplicitClique.lean#L38)
- [`Rainbow.ordinary`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.ordinary) · [OrdinaryClique.lean, line 59](../../lean/tensor-frontier/TensorFrontier/OrdinaryClique.lean#L59)
- [`Rainbow.ordinary_exact`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.ordinary_exact) · [OrdinaryClique.lean, line 69](../../lean/tensor-frontier/TensorFrontier/OrdinaryClique.lean#L69)
- [`Rainbow.rate`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.rate) · [ExplicitClique.lean, line 30](../../lean/tensor-frontier/TensorFrontier/ExplicitClique.lean#L30)
- [`Rainbow.uniform_exact`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.uniform_exact) · [OrdinaryClique.lean, line 78](../../lean/tensor-frontier/TensorFrontier/OrdinaryClique.lean#L78)
- [`Results.explicit_clique`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.explicit_clique) · [ArithmeticResults.lean, line 47](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L47)
- [`Results.ordinary_clique`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.ordinary_clique) · [ArithmeticResults.lean, line 42](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L42)

### VI.4 · Corollary 1.3

[Page 2](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=2) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L145)

Second separation using the explicit clique parameter from the triangle argument.

- [`Rainbow.not_fixed_parameter`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.not_fixed_parameter) · [ExplicitClique.lean, line 56](../../lean/tensor-frontier/TensorFrontier/ExplicitClique.lean#L56)
- [`Rainbow.separation`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.separation) · [ExplicitClique.lean, line 68](../../lean/tensor-frontier/TensorFrontier/ExplicitClique.lean#L68)
- [`Rainbow.slopes`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.slopes) · [ExplicitClique.lean, line 51](../../lean/tensor-frontier/TensorFrontier/ExplicitClique.lean#L51)
- [`Results.separation_by_triangles`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.separation_by_triangles) · [ArithmeticResults.lean, line 53](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L53)

### VI.5 · Theorem 1.4

[Page 2](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=2) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L164)

The projection route rules out all function times polynomial bounds. Exact clique witnesses both proper containments.

- [`Clique.no_border_FPT`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.no_border_fpt) · [Separation.lean, line 19](../../lean/tensor-frontier/TensorFrontier/Separation.lean#L19)
- [`Clique.not_mem`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.not_mem) · [Separation.lean, line 29](../../lean/tensor-frontier/TensorFrontier/Separation.lean#L29)
- [`Clique.strict`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.strict) · [Separation.lean, line 37](../../lean/tensor-frontier/TensorFrontier/Separation.lean#L37)
- [`Clique.strict_deg`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.strict_deg) · [Separation.lean, line 40](../../lean/tensor-frontier/TensorFrontier/Separation.lean#L40)
- [`Results.clique_not_VFPT`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.clique_not_vfpt) · [ArithmeticResults.lean, line 18](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L18)
- [`Results.vfpt_lt_vw1`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.vfpt_lt_vw1) · [ArithmeticResults.lean, line 21](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L21)
- [`Results.vfptdeg_lt_vwdeg1`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.vfptdeg_lt_vwdeg1) · [ArithmeticResults.lean, line 24](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L24)

### VI.6 · Section 2

[Page 2](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=2) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L184)

Degree of a weight sum and the one-variable test work for every weft bound.

- [`Param.Test.weight_bound`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-param.test.weight_bound) · [Verifiers.lean, line 37](../../lean/tensor-frontier/TensorFrontier/Verifiers.lean#L37)
- [`Param.inclusion`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-param.inclusion) · [Verifiers.lean, line 74](../../lean/tensor-frontier/TensorFrontier/Verifiers.lean#L74)
- [`Param.inclusion_deg`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-param.inclusion_deg) · [Verifiers.lean, line 85](../../lean/tensor-frontier/TensorFrontier/Verifiers.lean#L85)

### VI.7 · Section 2.1

[Page 3](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=3) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L216)

The verifier counts each subset once. Depth five, weft one and the node count also give the degree subfamily.

- [`Clique.by_degree`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.by_degree) · [Clique.lean, line 100](../../lean/tensor-frontier/TensorFrontier/Clique.lean#L100)
- [`Clique.family_value`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.family_value) · [CliqueEval.lean, line 36](../../lean/tensor-frontier/TensorFrontier/CliqueEval.lean#L36)
- [`Clique.member`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.member) · [CliqueEval.lean, line 43](../../lean/tensor-frontier/TensorFrontier/CliqueEval.lean#L43)
- [`Clique.member_deg`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.member_deg) · [CliqueEval.lean, line 46](../../lean/tensor-frontier/TensorFrontier/CliqueEval.lean#L46)
- [`Clique.verifier_tree`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.verifier_tree) · [CliqueTree.lean, line 44](../../lean/tensor-frontier/TensorFrontier/CliqueTree.lean#L44)

### VI.8 · Section 2.2

[Page 3](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=3) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L234)

Compatible choices give a bijection with assignments, including the induced coefficient for each assignment.

- [`Clique.projection_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.projection_eq) · [CliqueProjection.lean, line 57](../../lean/tensor-frontier/TensorFrontier/CliqueProjection.lean#L57)

### VI.9 · Proposition 2.1

[Page 3](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=3) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L264)

The graph transfer uses the exact degree cost, a dyadic choice of alphabet, and arbitrary full weights for all three models.

- [`Clique.Lower.exact`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.lower.exact) · [CliqueLower.lean, line 28](../../lean/tensor-frontier/TensorFrontier/CliqueLower.lean#L28)
- [`Clique.lower_of_graph`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.lower_of_graph) · [CliqueLower.lean, line 64](../../lean/tensor-frontier/TensorFrontier/CliqueLower.lean#L64)
- [`Clique.slopes`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-clique.slopes) · [CliqueLower.lean, line 78](../../lean/tensor-frontier/TensorFrontier/CliqueLower.lean#L78)
- [`Results.clique_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.clique_lower) · [ArithmeticResults.lean, line 14](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L14)

### VI.10 · Lemma 3.1

[Page 4](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=4) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L308)

Retaining one fiber class and covering it simultaneously costs at most three base-Q digits per coordinate.

- [`Robust.boxes`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.boxes) · [Boxes.lean, line 43](../../lean/tensor-frontier/TensorFrontier/Boxes.lean#L43)

### VI.11 · Section 3.1

[Page 4](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=4) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L340)

Reindex the box digits by the two ends of each ordered-pair copy.

- [`Robust.decode`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.decode) · [Decode.lean, line 34](../../lean/tensor-frontier/TensorFrontier/Decode.lean#L34)

### VI.12 · Lemma 3.2

[Page 5](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=5) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L367)

A common infinite-field tag specialization avoids cancellation in every required fiber.

- [`Robust.WireTest.full`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.wiretest.full) · [WireTags.lean, line 38](../../lean/tensor-frontier/TensorFrontier/WireTags.lean#L38)

### VI.13 · Lemma 4.1

[Page 5](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=5) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L404)

Circuit decomposition on arbitrary slot arrays, then a linear map of the degree vector.

- [`Robust.Tables.closure`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.tables.closure) · [TripleRank.lean, line 113](../../lean/tensor-frontier/TensorFrontier/TripleRank.lean#L113)

### VI.14 · Lemma 5.1

[Page 6](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=6) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L441)

The weighted variance lower bound yields a test of perimeter at most its square root.

- [`Robust.three_load`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.three_load) · [ForceTriangle.lean, line 57](../../lean/tensor-frontier/TensorFrontier/ForceTriangle.lean#L57)
- [`Robust.variance_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.variance_lower) · [ForceVariance.lean, line 71](../../lean/tensor-frontier/TensorFrontier/ForceVariance.lean#L71)

### VI.15 · Proposition 5.2

[Page 6](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=6) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L470)

Extend the price formula to distinct unit antipodes, then use one actual selected summand and all three load tests.

- [`Robust.antipodal`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.antipodal) · [Antipodal.lean, line 22](../../lean/tensor-frontier/TensorFrontier/Antipodal.lean#L22)
- [`Robust.total_price`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.total_price) · [Antipodal.lean, line 63](../../lean/tensor-frontier/TensorFrontier/Antipodal.lean#L63)

### VI.16 · Proposition 6.1

[Page 7](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=7) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L534)

Either a product of coefficient coordinates detects too many inputs or signed slot weights enforce the three loads. Includes repeated wires and loops.

- [`Robust.Inputs.border_bound`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.inputs.border_bound) · [InputBudget.lean, line 70](../../lean/tensor-frontier/TensorFrontier/InputBudget.lean#L70)
- [`Robust.Placement.balance`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.placement.balance) · [WireBlocks.lean, line 70](../../lean/tensor-frontier/TensorFrontier/WireBlocks.lean#L70)
- [`Robust.Placement.bundle_price`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.placement.bundle_price) · [BundlePrice.lean, line 51](../../lean/tensor-frontier/TensorFrontier/BundlePrice.lean#L51)
- [`Robust.Placement.demands`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.placement.demands) · [BundlePrice.lean, line 46](../../lean/tensor-frontier/TensorFrontier/BundlePrice.lean#L46)
- [`Robust.fixed_bundle`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.fixed_bundle) · [BoxPrice.lean, line 54](../../lean/tensor-frontier/TensorFrontier/BoxPrice.lean#L54)

### VI.17 · Section 7

[Page 8](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=8) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L606)

A common multiplier and a maximum over finitely many length lists remove support dependence.

- [`Robust.uniform`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-robust.uniform) · [BoxUniform.lean, line 59](../../lean/tensor-frontier/TensorFrontier/BoxUniform.lean#L59)

### VI.18 · Section 8

[Page 9](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=9) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L640)

Coloring and unique ordered tuples retain at least the inverse kth power of k of the support.

- [`Rainbow.color`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.color) · [Rainbow.lean, line 102](../../lean/tensor-frontier/TensorFrontier/Rainbow.lean#L102)
- [`Rainbow.projection_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.projection_eq) · [RainbowProjection.lean, line 38](../../lean/tensor-frontier/TensorFrontier/RainbowProjection.lean#L38)

### VI.19 · Lemma 8.1

[Page 9](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.pdf#page=9) · [LaTeX](../../complexity-theory/algebraic-complexity/papers/06-clique-polynomials.tex#L642)

Preserve the linear circuit size dependence when setting inputs to constants.

- [`Rainbow.transfer`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-rainbow.transfer) · [ColorCost.lean, line 24](../../lean/tensor-frontier/TensorFrontier/ColorCost.lean#L24)

<a id="paper-7"></a>

## VII · Short graph witnesses for arithmetic width

[Article](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### VII.1 · Theorem 1.1

[Page 2](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L146)

Three times the requested number of copies, subdivision at subcubic junctions and the two-sided occurrence count.

- [`Hom.exclusion`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.exclusion) · [ExcludedGrid.lean, line 52](../../lean/tensor-frontier/TensorFrontier/ExcludedGrid.lean#L52)
- [`Hom.short_of_width`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.short_of_width) · [Exclusion.lean, line 75](../../lean/tensor-frontier/TensorFrontier/Exclusion.lean#L75)

### VII.2 · Theorem 1.2

[Page 2](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L156)

The three shadow obstructions use balanced cuts, cutwidth and clear path intervals.

- [`Hom.Shadow.grid`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.shadow.grid) · [ShadowCuts.lean, line 66](../../lean/tensor-frontier/TensorFrontier/ShadowCuts.lean#L66)
- [`Hom.Shadow.interval`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.shadow.interval) · [ShadowPath.lean, line 57](../../lean/tensor-frontier/TensorFrontier/ShadowPath.lean#L57)
- [`Hom.Shadow.tree`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.shadow.tree) · [ShadowCuts.lean, line 83](../../lean/tensor-frontier/TensorFrontier/ShadowCuts.lean#L83)
- [`Hom.obstruction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.obstruction) · [Obstruction.lean, line 10](../../lean/tensor-frontier/TensorFrontier/Obstruction.lean#L10)

### VII.3 · Lemma 2.1

[Page 2](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L190)

Conversion of elimination plans to bags, including the linear case, and the converse used in dynamic programming.

- [`Hom.Pattern.Plan.width`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.pattern.plan.width) · [ZoneConversion.lean, line 106](../../lean/tensor-frontier/TensorFrontier/ZoneConversion.lean#L106)

### VII.4 · Proposition 2.2

[Page 3](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L220)

Boundary tables evaluate the sum at the stated construction and compiled sizes.

- [`Hom.width_upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.width_upper) · [Dynamic.lean, line 83](../../lean/tensor-frontier/TensorFrontier/Dynamic.lean#L83)

### VII.5 · Lemma 3.1

[Page 3](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L261)

Summing incidence labels in an additive monoid of exponent two leaves exactly the active hubs.

- [`Hom.Net.Flow.flag_sum`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.net.flow.flag_sum) · [Parity.lean, line 71](../../lean/tensor-frontier/TensorFrontier/Parity.lean#L71)

### VII.6 · Equation 3.1

[Page 4](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L281)

The parity identity for a cut gives a labeled outer boundary vertex.

- [`Hom.Net.Flow.shadow`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.net.flow.shadow) · [Shadow.lean, line 69](../../lean/tensor-frontier/TensorFrontier/Shadow.lean#L69)

### VII.7 · Lemma 5.1

[Page 5](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=5) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L376)

Induction on the vertex set with tight separators and deletion.

- [`Route.menger`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-route.menger) · [Menger.lean, line 39](../../lean/tensor-frontier/TensorFrontier/Menger.lean#L39)

### VII.8 · Proposition 5.2

[Page 5](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=5) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L402)

Rooted forest exclusion with at most w+2 vertices and its application to disjoint complete binary trees.

- [`Hom.Sweep.excluded`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sweep.excluded) · [Forest.lean, line 75](../../lean/tensor-frontier/TensorFrontier/Forest.lean#L75)
- [`Hom.forest_theorem`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.forest_theorem) · [Forest.lean, line 101](../../lean/tensor-frontier/TensorFrontier/Forest.lean#L101)

### VII.9 · Lemma 6.1

[Page 6](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L462)

A bounded set of connected exterior regions links in every ordered pair if the treewidth threshold fails.

- [`Hom.Mesh.of_width`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.mesh.of_width) · [Mesh.lean, line 55](../../lean/tensor-frontier/TensorFrontier/Mesh.lean#L55)

### VII.10 · Lemma 7.1

[Page 7](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L508)

The ordered subsequence uses at most 2h columns per choice.

- [`Route.Critical.sequence`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-route.critical.sequence) · [Yardstick.lean, line 57](../../lean/tensor-frontier/TensorFrontier/Yardstick.lean#L57)

### VII.11 · Lemma 7.2

[Page 7](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L533)

Simultaneous routing with the recursive reserve under absence of an ordered crossing.

- [`Route.reroute`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-route.reroute) · [Reroute.lean, line 45](../../lean/tensor-frontier/TensorFrontier/Reroute.lean#L45)

### VII.12 · Lemma 7.3

[Page 7](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L562)

The auxiliary row graph supplies a long path or n vertices at one level.

- [`Route.Transversal.choose_rows`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-route.transversal.choose_rows) · [LevelSet.lean, line 31](../../lean/tensor-frontier/TensorFrontier/LevelSet.lean#L31)

### VII.13 · Proposition 7.4

[Page 8](../../complexity-theory/graph-polynomials/papers/07-graph-width.pdf#page=8) · [LaTeX](../../complexity-theory/graph-polynomials/papers/07-graph-width.tex#L582)

Repeated row choices, contiguous column groups and the alternative from simultaneous routing.

- [`Hom.grid_of_crossing`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.grid_of_crossing) · [ExcludedGrid.lean, line 21](../../lean/tensor-frontier/TensorFrontier/ExcludedGrid.lean#L21)
- [`Hom.grid_theorem`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.grid_theorem) · [ExcludedGrid.lean, line 41](../../lean/tensor-frontier/TensorFrontier/ExcludedGrid.lean#L41)

<a id="paper-8"></a>

## VIII · Width and cancellation in homomorphism polynomials

[Article](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### VIII.1 · Section 1

[Page 1](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=1) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L91)

Additive functional criterion for positive integral combinations.

- [`Hom.NoCancellation.of_functional`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.nocancellation.of_functional) · [Recognition.lean, line 16](../../lean/tensor-frontier/TensorFrontier/Recognition.lean#L16)

### VIII.2 · Theorem 1.1

[Page 2](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L146)

Ordinary and two border classifications, including the field-specific intermediate forms and specializations to individual models.

- [`Hom.Signed.classification`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.classification) · [Classification.lean, line 68](../../lean/tensor-frontier/TensorFrontier/Classification.lean#L68)
- [`Hom.Signed.classification_of_flats`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.classification_of_flats) · [FlatInput.lean, line 27](../../lean/tensor-frontier/TensorFrontier/FlatInput.lean#L27)
- [`Hom.Signed.classification_slack`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.classification_slack) · [Classification.lean, line 76](../../lean/tensor-frontier/TensorFrontier/Classification.lean#L76)
- [`Hom.Signed.component_classification`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.component_classification) · [Single.lean, line 40](../../lean/tensor-frontier/TensorFrontier/Single.lean#L40)
- [`Hom.Signed.no_VP`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.no_vp) · [Classification.lean, line 87](../../lean/tensor-frontier/TensorFrontier/Classification.lean#L87)
- [`Hom.Signed.pathwidth`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.pathwidth) · [FlatInput.lean, line 42](../../lean/tensor-frontier/TensorFrontier/FlatInput.lean#L42)
- [`Hom.Signed.positive_classification`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.positive_classification) · [PositiveWidth.lean, line 87](../../lean/tensor-frontier/TensorFrontier/PositiveWidth.lean#L87)
- [`Hom.Signed.treedepth`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.treedepth) · [FlatInput.lean, line 47](../../lean/tensor-frontier/TensorFrontier/FlatInput.lean#L47)
- [`Hom.Signed.treewidth`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.treewidth) · [FlatInput.lean, line 37](../../lean/tensor-frontier/TensorFrontier/FlatInput.lean#L37)
- [`Hom.Signed.unbounded_treewidth`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.unbounded_treewidth) · [FlatInput.lean, line 32](../../lean/tensor-frontier/TensorFrontier/FlatInput.lean#L32)
- [`Results.no_VP`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.no_vp) · [ArithmeticResults.lean, line 115](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L115)
- [`Results.signed`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.signed) · [ArithmeticResults.lean, line 94](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L94)
- [`Results.signed_components`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.signed_components) · [ArithmeticResults.lean, line 110](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L110)
- [`Results.signed_slack`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.signed_slack) · [ArithmeticResults.lean, line 120](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L120)

### VIII.3 · Theorem 1.2

[Page 2](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L157)

Necessary width under extended list budgets, and exclusion of any bounded-width re-expression. Section 5 gives the integer version with an eventual choice of regime.

- [`Hom.Signed.any_representation`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.any_representation) · [Representations.lean, line 42](../../lean/tensor-frontier/TensorFrontier/Representations.lean#L42)
- [`Hom.Signed.necessity`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.necessity) · [Necessity.lean, line 36](../../lean/tensor-frontier/TensorFrontier/Necessity.lean#L36)
- [`Hom.Signed.positive_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.positive_lower) · [PositiveWidth.lean, line 63](../../lean/tensor-frontier/TensorFrontier/PositiveWidth.lean#L63)
- [`Hom.Signed.representation`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.representation) · [Representations.lean, line 60](../../lean/tensor-frontier/TensorFrontier/Representations.lean#L60)
- [`Hom.Signed.representation_positive`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.representation_positive) · [Representations.lean, line 71](../../lean/tensor-frontier/TensorFrontier/Representations.lean#L71)
- [`Hom.Signed.representation_slack`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.representation_slack) · [Representations.lean, line 66](../../lean/tensor-frontier/TensorFrontier/Representations.lean#L66)
- [`Hom.Signed.subexponential_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.subexponential_lower) · [Classification.lean, line 52](../../lean/tensor-frontier/TensorFrontier/Classification.lean#L52)
- [`Hom.Signed.unlimited_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.unlimited_lower) · [Classification.lean, line 59](../../lean/tensor-frontier/TensorFrontier/Classification.lean#L59)
- [`Results.longer_lists`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.longer_lists) · [ArithmeticResults.lean, line 126](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L126)
- [`Results.unlimited_lists`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.unlimited_lists) · [ArithmeticResults.lean, line 131](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L131)

### VIII.4 · Corollary 1.3

[Page 2](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L171)

Single patterns need only an edge bound in the arithmetic classification. Representation has no such bound.

- [`Hom.Single.classification`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.single.classification) · [Single.lean, line 109](../../lean/tensor-frontier/TensorFrontier/Single.lean#L109)
- [`Hom.Single.representation`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.single.representation) · [Representations.lean, line 90](../../lean/tensor-frontier/TensorFrontier/Representations.lean#L90)
- [`Results.single`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.single) · [ArithmeticResults.lean, line 82](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L82)

### VIII.5 · Example 1.4

[Page 2](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L195)

The star example distinguishes the stated Omega condition from unboundedness.

- [`Hom.Outlook.literal`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.outlook.literal) · [Outlook.lean, line 106](../../lean/tensor-frontier/TensorFrontier/Outlook.lean#L106)

### VIII.6 · Section 1.1

[Page 3](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L206)

Actual homogeneous degrees, including the coefficient condition for positive host order, and equivalence of the border conventions.

- [`Hom.NoCancellation.degree`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.nocancellation.degree) · [Positive.lean, line 23](../../lean/tensor-frontier/TensorFrontier/Positive.lean#L23)
- [`Hom.Signed.components`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.components) · [Single.lean, line 32](../../lean/tensor-frontier/TensorFrontier/Single.lean#L32)
- [`Hom.actual_degree`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.actual_degree) · [ActualDegree.lean, line 54](../../lean/tensor-frontier/TensorFrontier/ActualDegree.lean#L54)

### VIII.7 · Proposition 2.2

[Page 4](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L316)

The same live histogram gives full-support substitutions and detects an eligible term in every presentation.

- [`Hom.Kit.detects`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.kit.detects) · [Detection.lean, line 41](../../lean/tensor-frontier/TensorFrontier/Detection.lean#L41)
- [`Hom.Kit.extraction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.kit.extraction) · [Extract.lean, line 92](../../lean/tensor-frontier/TensorFrontier/Extract.lean#L92)

### VIII.8 · Lemma 3.1

[Page 5](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=5) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L409)

A coordinatewise maximal eligible pattern gives a noncancelling tag.

- [`Hom.Kit.distinct_live`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.kit.distinct_live) · [DistinctRegime.lean, line 17](../../lean/tensor-frontier/TensorFrontier/DistinctRegime.lean#L17)

### VIII.9 · Lemma 3.2

[Page 6](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L432)

Grouping by pattern turns auxiliary tags into a small matrix test.

- [`Hom.Kit.narrow_live`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.kit.narrow_live) · [NarrowRegime.lean, line 45](../../lean/tensor-frontier/TensorFrontier/NarrowRegime.lean#L45)

### VIII.10 · Lemma 3.3

[Page 6](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L456)

The coefficient criterion and the one-name palette of Section 5 give recovery.

- [`Hom.recover_positive`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.recover_positive) · [Positive.lean, line 56](../../lean/tensor-frontier/TensorFrontier/Positive.lean#L56)

### VIII.11 · Lemma 4.1

[Page 6](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L482)

Exactly the prescribed positive moments vanish in a rich algebraically closed extension.

- [`Moments.zero_pattern`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-moments.zero_pattern) · [ZeroSet.lean, line 22](../../lean/tensor-frontier/TensorFrontier/ZeroSet.lean#L22)

### VIII.12 · Lemma 4.2

[Page 7](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L509)

Prescribed zero set and the quadratic cost in the logarithm of sparsity.

- [`Moments.sparse`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-moments.sparse) · [Sparse.lean, line 42](../../lean/tensor-frontier/TensorFrontier/Sparse.lean#L42)

### VIII.13 · Proposition 4.3

[Page 7](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L547)

Finite differences remove unrestricted terms of smaller degree.

- [`Moments.high_nonzero`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-moments.high_nonzero) · [HighPart.lean, line 75](../../lean/tensor-frontier/TensorFrontier/HighPart.lean#L75)

### VIII.14 · Proposition 4.4

[Page 8](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.pdf#page=8) · [LaTeX](../../complexity-theory/graph-polynomials/papers/08-homomorphism-width.tex#L572)

Row vector profiles allow the small side to vary across terms.

- [`Hom.small_side_support`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.small_side_support) · [SmallSide.lean, line 92](../../lean/tensor-frontier/TensorFrontier/SmallSide.lean#L92)

<a id="paper-9"></a>

## IX · Gate orbits, rigid circuits and width on square matrices

[Article](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### IX.1 · Theorem 1.1

[Page 2](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L143)

The presentation characterization includes rigid and chosen lifts, for arbitrary square polynomial families.

- [`Hom.Sym.Symmetric.representable`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.symmetric.representable) · [SymmetricLower.lean, line 81](../../lean/tensor-frontier/TensorFrontier/SymmetricLower.lean#L81)
- [`Hom.Sym.characterization`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.characterization) · [SymmetricUpper.lean, line 83](../../lean/tensor-frontier/TensorFrontier/SymmetricUpper.lean#L83)
- [`Hom.Sym.rigid_characterization`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.rigid_characterization) · [RigidSymmetry.lean, line 61](../../lean/tensor-frontier/TensorFrontier/RigidSymmetry.lean#L61)
- [`Hom.Sym.rigid_iff`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.rigid_iff) · [RigidSymmetry.lean, line 72](../../lean/tensor-frontier/TensorFrontier/RigidSymmetry.lean#L72)

### IX.2 · Theorem 1.2

[Page 2](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L165)

Five tests for each model, extended symmetric-only bounds, and comparisons of ordinary and symmetric size.

- [`Hom.Signed.Conditions`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.conditions) · [Recognition.lean, line 36](../../lean/tensor-frontier/TensorFrontier/Recognition.lean#L36)
- [`Hom.Signed.Tests`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.tests) · [Recognition.lean, line 43](../../lean/tensor-frontier/TensorFrontier/Recognition.lean#L43)
- [`Hom.Signed.recognition`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.recognition) · [Recognition.lean, line 52](../../lean/tensor-frontier/TensorFrontier/Recognition.lean#L52)
- [`Hom.Signed.rigid`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.rigid) · [RigidSymmetry.lean, line 80](../../lean/tensor-frontier/TensorFrontier/RigidSymmetry.lean#L80)
- [`Hom.Signed.rigid_ordinary`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.rigid_ordinary) · [RigidSymmetry.lean, line 96](../../lean/tensor-frontier/TensorFrontier/RigidSymmetry.lean#L96)
- [`Hom.Signed.rigid_positive`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.rigid_positive) · [RigidSymmetry.lean, line 88](../../lean/tensor-frontier/TensorFrontier/RigidSymmetry.lean#L88)
- [`Hom.Signed.rigid_slack`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.rigid_slack) · [RigidSymmetry.lean, line 84](../../lean/tensor-frontier/TensorFrontier/RigidSymmetry.lean#L84)
- [`Hom.Signed.symmetric`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.symmetric) · [SymmetricResults.lean, line 21](../../lean/tensor-frontier/TensorFrontier/SymmetricResults.lean#L21)
- [`Hom.Signed.symmetric_ordinary`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.symmetric_ordinary) · [SymmetricResults.lean, line 39](../../lean/tensor-frontier/TensorFrontier/SymmetricResults.lean#L39)
- [`Hom.Signed.symmetric_positive`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.symmetric_positive) · [SymmetricResults.lean, line 29](../../lean/tensor-frontier/TensorFrontier/SymmetricResults.lean#L29)
- [`Hom.Signed.symmetric_slack`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.signed.symmetric_slack) · [SymmetricResults.lean, line 25](../../lean/tensor-frontier/TensorFrontier/SymmetricResults.lean#L25)
- [`Results.recognition`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.recognition) · [ArithmeticResults.lean, line 136](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L136)
- [`Results.rigid_symmetry`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.rigid_symmetry) · [ArithmeticResults.lean, line 104](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L104)
- [`Results.symmetry`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.symmetry) · [ArithmeticResults.lean, line 99](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L99)

### IX.3 · Corollary 1.3

[Page 3](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L202)

Single-pattern orbit tests need no volume restriction and agree with arithmetic size under polynomial edge count.

- [`Hom.Single.rigid`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.single.rigid) · [RigidSymmetry.lean, line 92](../../lean/tensor-frontier/TensorFrontier/RigidSymmetry.lean#L92)
- [`Hom.Single.symmetric`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.single.symmetric) · [SymmetricResults.lean, line 35](../../lean/tensor-frontier/TensorFrontier/SymmetricResults.lean#L35)
- [`Hom.Single.symmetry`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.single.symmetry) · [Outlook.lean, line 19](../../lean/tensor-frontier/TensorFrontier/Outlook.lean#L19)
- [`Results.single_orbits`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.single_orbits) · [ArithmeticResults.lean, line 151](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L151)
- [`Results.single_symmetry`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.single_symmetry) · [ArithmeticResults.lean, line 88](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L88)

### IX.4 · Lemma 2.1

[Page 3](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L235)

Doubling followed by moving a minimum support gives the bound for distinguishable objects.

- [`Hom.Sym.Action.support_bound`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.action.support_bound) · [OrbitGrowth.lean, line 105](../../lean/tensor-frontier/TensorFrontier/OrbitGrowth.lean#L105)

### IX.5 · Lemma 2.2

[Page 3](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L256)

Pairs of gate multisets and traces determined by one gate have bounded support.

- [`Hom.Sym.DAG.Trace.bound`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.dag.trace.bound) · [GateNames.lean, line 109](../../lean/tensor-frontier/TensorFrontier/GateNames.lean#L109)
- [`Hom.Sym.DAG.data_small`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.dag.data_small) · [GateNames.lean, line 57](../../lean/tensor-frontier/TensorFrontier/GateNames.lean#L57)

### IX.6 · Lemma 3.1

[Page 4](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L318)

Stabilizer averaging drops one free name at a time.

- [`Hom.Sym.Scoped.average`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.scoped.average) · [OneName.lean, line 92](../../lean/tensor-frontier/TensorFrontier/OneName.lean#L92)

### IX.7 · Lemma 3.2

[Page 4](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L335)

Newton identities imply the product criterion for arbitrary commutative algebras.

- [`Hom.Sym.product_of_powers`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.product_of_powers) · [SymmetricProducts.lean, line 44](../../lean/tensor-frontier/TensorFrontier/SymmetricProducts.lean#L44)

### IX.8 · Proposition 3.3

[Page 5](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=5) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L367)

The total expression budget is twice 2b+2. A full-name fallback covers the finitely many small indices.

- [`Hom.Sym.DAG.expanded`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.dag.expanded) · [CircuitExpansion.lean, line 106](../../lean/tensor-frontier/TensorFrontier/CircuitExpansion.lean#L106)

### IX.9 · Proposition 4.1

[Page 5](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=5) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L405)

The fragment invariant also handles expressions with free names.

- [`Hom.Sym.Expr.graphs`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.expr.graphs) · [ExpressionGraph.lean, line 91](../../lean/tensor-frontier/TensorFrontier/ExpressionGraph.lean#L91)

### IX.10 · Proposition 5.1

[Page 7](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L452)

Tables from plans have faithful addresses, use all earlier outputs, and yield the stated orbit bound.

- [`Hom.Sym.Provides.addressed`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.provides.addressed) · [GateLayers.lean, line 115](../../lean/tensor-frontier/TensorFrontier/GateLayers.lean#L115)
- [`Hom.Sym.context_table`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.context_table) · [GatePlans.lean, line 97](../../lean/tensor-frontier/TensorFrontier/GatePlans.lean#L97)
- [`Hom.Sym.pattern_upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.pattern_upper) · [SymmetricUpper.lean, line 48](../../lean/tensor-frontier/TensorFrontier/SymmetricUpper.lean#L48)
- [`Hom.Sym.presentation_upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.presentation_upper) · [SymmetricUpper.lean, line 69](../../lean/tensor-frontier/TensorFrontier/SymmetricUpper.lean#L69)

### IX.11 · Proposition 6.1

[Page 8](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.pdf#page=8) · [LaTeX](../../complexity-theory/graph-polynomials/papers/09-symmetric-circuits.tex#L508)

The zero markers force unique lifts. They preserve the gate type, rootedness and the internal orbit budget.

- [`Hom.Sym.DAG.unique`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.dag.unique) · [Rigid.lean, line 30](../../lean/tensor-frontier/TensorFrontier/Rigid.lean#L30)
- [`Hom.Sym.Marked.kind`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.marked.kind) · [MarkedKind.lean, line 79](../../lean/tensor-frontier/TensorFrontier/MarkedKind.lean#L79)
- [`Hom.Sym.Marked.rigid`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.marked.rigid) · [Rigid.lean, line 49](../../lean/tensor-frontier/TensorFrontier/Rigid.lean#L49)
- [`Hom.Sym.Marked.rooted`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.marked.rooted) · [MarkedKind.lean, line 49](../../lean/tensor-frontier/TensorFrontier/MarkedKind.lean#L49)
- [`Hom.Sym.Marked.small`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.marked.small) · [MarkedKind.lean, line 88](../../lean/tensor-frontier/TensorFrontier/MarkedKind.lean#L88)
- [`Hom.Sym.rigid_upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.sym.rigid_upper) · [RigidSymmetry.lean, line 54](../../lean/tensor-frontier/TensorFrontier/RigidSymmetry.lean#L54)

<a id="paper-10"></a>

## X · When gate orbits characterize treewidth on rectangular matrices

[Article](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### X.1 · Theorem 1.1

[Page 2](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L151)

The separate characterization includes rigidity for arbitrary schedules.

- [`Hom.Rectangular.separate_iff`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.separate_iff) · [RectRepair.lean, line 53](../../lean/tensor-frontier/TensorFrontier/RectRepair.lean#L53)

### X.2 · Theorem 1.2

[Page 2](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L159)

Global schedule criteria on simple and rational inputs and for presentations. The single-pattern obstruction proves each converse. Paper XIII also gives the injective route.

- [`Hom.Rectangular.OnePattern.criterion`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.onepattern.criterion) · [SingleRectangles.lean, line 76](../../lean/tensor-frontier/TensorFrontier/SingleRectangles.lean#L76)
- [`Hom.Rectangular.criterion`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.criterion) · [RectSchedule.lean, line 84](../../lean/tensor-frontier/TensorFrontier/RectSchedule.lean#L84)
- [`Hom.Rectangular.orbit_iff`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.orbit_iff) · [RectRepair.lean, line 59](../../lean/tensor-frontier/TensorFrontier/RectRepair.lean#L59)
- [`Hom.Rectangular.presentation_criterion`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.presentation_criterion) · [RectRepair.lean, line 66](../../lean/tensor-frontier/TensorFrontier/RectRepair.lean#L66)

### X.3 · Theorem 1.3

[Page 2](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L175)

One complete bipartite pattern rules out even Boolean agreement for any bounded-width presentation. This includes all pairs over the rationals.

- [`Hom.Rectangular.OnePattern.all_pairs`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.onepattern.all_pairs) · [SingleImplications.lean, line 53](../../lean/tensor-frontier/TensorFrontier/SingleImplications.lean#L53)
- [`Hom.Rectangular.OnePattern.necessary`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.onepattern.necessary) · [SingleRectangles.lean, line 58](../../lean/tensor-frontier/TensorFrontier/SingleRectangles.lean#L58)
- [`Hom.Rectangular.OnePattern.single`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.onepattern.single) · [SingleImplications.lean, line 35](../../lean/tensor-frontier/TensorFrontier/SingleImplications.lean#L35)

### X.4 · Lemma 2.1

[Page 3](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L215)

The sufficient game condition gives invariance of all counting sentences.

- [`Counting.BijectiveGame.indist`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.bijectivegame.indist) · [CountingMoves.lean, line 71](../../lean/tensor-frontier/TensorFrontier/CountingMoves.lean#L71)

### X.5 · Proposition 2.2

[Page 3](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L238)

Plan evaluation on squares preserves all three width bounds. Zero-block padding preserves the values and counting equivalence.

- [`Hom.Pattern.Logic.eval_width`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.pattern.logic.eval_width) · [CountingPlan.lean, line 74](../../lean/tensor-frontier/TensorFrontier/CountingPlan.lean#L74)
- [`Hom.Rectangular.Representable.width`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.representable.width) · [RectPresentations.lean, line 56](../../lean/tensor-frontier/TensorFrontier/RectPresentations.lean#L56)
- [`Hom.Rectangular.Square.hom`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.square.hom) · [RectSquareHom.lean, line 34](../../lean/tensor-frontier/TensorFrontier/RectSquareHom.lean#L34)
- [`Hom.Rectangular.Square.preserve`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.square.preserve) · [RectSquareLogic.lean, line 66](../../lean/tensor-frontier/TensorFrontier/RectSquareLogic.lean#L66)

### X.6 · Section 3.1

[Page 4](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L319)

The direct proof compares multiplicities of child values under extensions of paired supports.

- [`Hom.Rectangular.SmallOrbits.width`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.smallorbits.width) · [RectWidth.lean, line 101](../../lean/tensor-frontier/TensorFrontier/RectWidth.lean#L101)

### X.7 · Section 3.2

[Page 5](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=5) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L359)

Restrictions, dummy-name deletion and rectangular averages recover a presentation with one width bound.

- [`Hom.Rectangular.Separate.span`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.separate.span) · [RectSimulate.lean, line 93](../../lean/tensor-frontier/TensorFrontier/RectSimulate.lean#L93)
- [`Hom.Rectangular.SmallOrbits.span`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.smallorbits.span) · [RectSimulate.lean, line 101](../../lean/tensor-frontier/TensorFrontier/RectSimulate.lean#L101)

### X.8 · Section 4

[Page 5](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=5) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L417)

One rigid circuit gives simultaneous full, row and column image bounds from a presentation.

- [`Hom.Rectangular.Representable.circuits`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.representable.circuits) · [RectRepair.lean, line 42](../../lean/tensor-frontier/TensorFrontier/RectRepair.lean#L42)
- [`Hom.Rectangular.Restriction.upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.restriction.upper) · [RectConstruction.lean, line 25](../../lean/tensor-frontier/TensorFrontier/RectConstruction.lean#L25)

### X.9 · Proposition 5.1

[Page 6](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L469)

The four-level tree compiles to a rigid circuit within the explicit gates and wires bound.

- [`Hom.Rectangular.OnePattern.cheap`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.onepattern.cheap) · [SingleRectangles.lean, line 46](../../lean/tensor-frontier/TensorFrontier/SingleRectangles.lean#L46)
- [`Hom.Rectangular.OnePattern.upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.onepattern.upper) · [SingleUpper.lean, line 63](../../lean/tensor-frontier/TensorFrontier/SingleUpper.lean#L63)

### X.10 · Proposition 5.2

[Page 6](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/10-rectangular-symmetry.tex#L494)

The deleted color pairs distinguish homomorphism counts while the counting game is preserved.

- [`Hom.Rectangular.OnePattern.lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.onepattern.lower) · [SingleLower.lean, line 46](../../lean/tensor-frontier/TensorFrontier/SingleLower.lean#L46)

<a id="paper-11"></a>

## XI · A two-variable counterexample to the logical vertex cover conjecture

[Article](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf) · [LaTeX](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### XI.1 · Section 1

[Page 1](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf#page=1) · [LaTeX](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.tex#L86)

Permutation-pair sum, normalization, rational evaluation and the empty case.

- [`Counting.eval_formal`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.eval_formal) · [SubgraphRows.lean, line 28](../../lean/tensor-frontier/TensorFrontier/SubgraphRows.lean#L28)
- [`Counting.formal_empty`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.formal_empty) · [RowExpansion.lean, line 51](../../lean/tensor-frontier/TensorFrontier/RowExpansion.lean#L51)

### XI.2 · Theorem 1.1

[Page 1](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf#page=1) · [LaTeX](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.tex#L121)

Simultaneous satisfaction of conditions 2, 3 and 4 with unbounded logical vertex cover in the specified version of Conjecture 7.7.

- [`Counting.all_three`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.all_three) · [RowCounterexample.lean, line 52](../../lean/tensor-frontier/TensorFrontier/RowCounterexample.lean#L52)
- [`Counting.counterexample`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.counterexample) · [LogicalCover.lean, line 114](../../lean/tensor-frontier/TensorFrontier/LogicalCover.lean#L114)
- [`Counting.not_conjecture_7_7`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.not_conjecture_7_7) · [LogicalCover.lean, line 124](../../lean/tensor-frontier/TensorFrontier/LogicalCover.lean#L124)

### XI.3 · Section 3

[Page 2](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.tex#L191)

Fibers of the selection map have common automorphism multiplicity when there is at least one column. Interpolation uses n+1 points.

- [`Counting.interpolate_half`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.interpolate_half) · [RowInterpolation.lean, line 24](../../lean/tensor-frontier/TensorFrontier/RowInterpolation.lean#L24)
- [`Counting.multiplicity`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.multiplicity) · [SubgraphRows.lean, line 84](../../lean/tensor-frontier/TensorFrontier/SubgraphRows.lean#L84)
- [`Counting.normal_half`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.normal_half) · [RowExpansion.lean, line 38](../../lean/tensor-frontier/TensorFrontier/RowExpansion.lean#L38)

### XI.4 · Section 4

[Page 3](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.tex#L224)

Distinct triples force rigidity. The interpolation construction has one input for each used label, with the constant circuit for empty dimensions.

- [`Counting.Interp.rigid`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.interp.rigid) · [RowSymmetry.lean, line 88](../../lean/tensor-frontier/TensorFrontier/RowSymmetry.lean#L88)
- [`Counting.Network.orbit_size`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.network.orbit_size) · [RowNetwork.lean, line 81](../../lean/tensor-frontier/TensorFrontier/RowNetwork.lean#L81)
- [`Counting.Network.rigid_of_distinct`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.network.rigid_of_distinct) · [RowNetwork.lean, line 54](../../lean/tensor-frontier/TensorFrontier/RowNetwork.lean#L54)
- [`Counting.symmetric_half`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.symmetric_half) · [RowCounterexample.lean, line 39](../../lean/tensor-frontier/TensorFrontier/RowCounterexample.lean#L39)

### XI.5 · Section 4.1

[Page 4](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.tex#L275)

Input and internal wire counts and the bound including all gates and wires.

- [`Counting.Interp.quadratic`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.interp.quadratic) · [RowCost.lean, line 38](../../lean/tensor-frontier/TensorFrontier/RowCost.lean#L38)
- [`Counting.Interp.wire_count`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.interp.wire_count) · [RowCost.lean, line 32](../../lean/tensor-frontier/TensorFrontier/RowCost.lean#L32)

### XI.6 · Section 5

[Page 4](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/11-subgraph-counterexample.tex#L288)

Binary formula bound after repeating each product in each sample.

- [`Counting.formula_half`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.formula_half) · [RowFormula.lean, line 45](../../lean/tensor-frontier/TensorFrontier/RowFormula.lean#L45)

<a id="paper-12"></a>

## XII · Matching number and injective polynomials with unused positions

[Article](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### XII.1 · Theorem 1.1

[Page 1](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=1) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L111)

Arithmetic classification under a power gap and counting classification under growing room. The full version supplies spectral flats.

- [`Hom.Inj.Family.classification`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.family.classification) · [SubgraphClassification.lean, line 60](../../lean/tensor-frontier/TensorFrontier/SubgraphClassification.lean#L60)
- [`Hom.Inj.Family.logic`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.family.logic) · [SubgraphLogic.lean, line 28](../../lean/tensor-frontier/TensorFrontier/SubgraphLogic.lean#L28)
- [`Results.subgraph_classification`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.subgraph_classification) · [ArithmeticResults.lean, line 65](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L65)

### XII.2 · Theorem 1.2

[Page 2](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L140)

Counting width from a square presentation after scalar cancellation, the matching condition, and both symmetry variants.

- [`Hom.Inj.logic_of_presentation`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.logic_of_presentation) · [InjectivePresentation.lean, line 58](../../lean/tensor-frontier/TensorFrontier/InjectivePresentation.lean#L58)
- [`Hom.Inj.square_orbits`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.square_orbits) · [SubgraphOrbits.lean, line 22](../../lean/tensor-frontier/TensorFrontier/SubgraphOrbits.lean#L22)

### XII.3 · Theorem 1.3

[Page 2](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L163)

The finite circuit obstruction includes a degree cap for parallel edges. The simple case doubles the exponent to absorb the degree.

- [`Hom.Inj.lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.lower) · [MatchingLower.lean, line 38](../../lean/tensor-frontier/TensorFrontier/MatchingLower.lean#L38)
- [`Hom.Inj.simple_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.simple_lower) · [MatchingLower.lean, line 67](../../lean/tensor-frontier/TensorFrontier/MatchingLower.lean#L67)
- [`Results.subgraph_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.subgraph_lower) · [ArithmeticResults.lean, line 58](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L58)

### XII.4 · Section 2.1

[Page 2](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L185)

Capacity fibers count independent injections. The two grid functionals give the sign and magnitude of each leading term.

- [`Hom.Inj.clone_transfer`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.clone_transfer) · [CloneReduction.lean, line 85](../../lean/tensor-frontier/TensorFrontier/CloneReduction.lean#L85)
- [`Hom.Inj.count_lifts`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.count_lifts) · [CloneFibers.lean, line 88](../../lean/tensor-frontier/TensorFrontier/CloneFibers.lean#L88)
- [`Hom.Inj.pool_leading`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.pool_leading) · [ClonePolynomial.lean, line 89](../../lean/tensor-frontier/TensorFrontier/ClonePolynomial.lean#L89)
- [`Hom.Inj.selectors`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.selectors) · [CloneSamples.lean, line 54](../../lean/tensor-frontier/TensorFrontier/CloneSamples.lean#L54)

### XII.5 · Lemma 2.2

[Page 3](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L252)

Alternation and one scalar coefficient isolate one occurrence per color.

- [`Hom.Inj.color_select`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.color_select) · [ColorFilter.lean, line 90](../../lean/tensor-frontier/TensorFrontier/ColorFilter.lean#L90)

### XII.6 · Proposition 2.3

[Page 3](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L266)

Quadratic projection and positive integral mass from any matching of k squared edges.

- [`Hom.Inj.filter_project`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.filter_project) · [MatchingProjection.lean, line 96](../../lean/tensor-frontier/TensorFrontier/MatchingProjection.lean#L96)
- [`Hom.Inj.mass_pos`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.mass_pos) · [MatchingWitness.lean, line 83](../../lean/tensor-frontier/TensorFrontier/MatchingWitness.lean#L83)

### XII.7 · Section 3

[Page 4](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L306)

A positive mass contribution at zero charge contrasts with the empty support at a unit charge.

- [`Hom.Inj.Parity.separates`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.parity.separates) · [ParityObstruction.lean, line 41](../../lean/tensor-frontier/TensorFrontier/ParityObstruction.lean#L41)
- [`Hom.Inj.counting_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.counting_lower) · [MatchingWidth.lean, line 42](../../lean/tensor-frontier/TensorFrontier/MatchingWidth.lean#L42)

### XII.8 · Lemma 3.1

[Page 4](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L308)

Abstract shade test and permutations on the copied rational boards.

- [`Hom.Inj.Parity.parity_game`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.parity.parity_game) · [ParityGame.lean, line 67](../../lean/tensor-frontier/TensorFrontier/ParityGame.lean#L67)
- [`Hom.Inj.Parity.twin`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.parity.twin) · [ParityBoards.lean, line 46](../../lean/tensor-frontier/TensorFrontier/ParityBoards.lean#L46)

### XII.9 · Lemma 4.1

[Page 5](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=5) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L387)

The diagonal table projects the selected array to a weighted clique. The coefficient transfer gives the displayed polynomial overhead.

- [`Hom.Inj.extract`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.extract) · [MatchingCost.lean, line 61](../../lean/tensor-frontier/TensorFrontier/MatchingCost.lean#L61)
- [`Hom.Inj.matching_project`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.matching_project) · [MatchingClique.lean, line 83](../../lean/tensor-frontier/TensorFrontier/MatchingClique.lean#L83)

### XII.10 · Lemma 5.1

[Page 6](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L436)

Maximal matching endpoints supply pins. The branch formula groups the two injections in a commutative semiring.

- [`Hom.Inj.Cover.branches`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.cover.branches) · [CoverSum.lean, line 18](../../lean/tensor-frontier/TensorFrontier/CoverSum.lean#L18)
- [`Hom.Inj.Cover.pins`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.cover.pins) · [MatchingCover.lean, line 25](../../lean/tensor-frontier/TensorFrontier/MatchingCover.lean#L25)

### XII.11 · Lemma 5.2

[Page 6](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L460)

Interpolation includes an unused-position type and the common fiber multiplicity.

- [`Hom.Inj.Cover.place_grid`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.cover.place_grid) · [TypeInjection.lean, line 45](../../lean/tensor-frontier/TensorFrontier/TypeInjection.lean#L45)

### XII.12 · Proposition 5.3

[Page 6](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L485)

Formula construction over infinite fields converted to the three models with explicit costs.

- [`Hom.Inj.Cover.upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.cover.upper) · [CoverFormula.lean, line 77](../../lean/tensor-frontier/TensorFrontier/CoverFormula.lean#L77)

### XII.13 · Section 5.1

[Page 7](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L510)

A fresh variable in addition to the pinned cover suffices.

- [`Hom.Inj.Cover.width`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.cover.width) · [CoverLogic.lean, line 51](../../lean/tensor-frontier/TensorFrontier/CoverLogic.lean#L51)

### XII.14 · Lemma 5.4

[Page 7](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L512)

Pair extensions by injections using one-symbol replies of the indicated sort.

- [`Counting.Play.Replies.injections`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-counting.play.replies.injections) · [ProfileInjections.lean, line 21](../../lean/tensor-frontier/TensorFrontier/ProfileInjections.lean#L21)

### XII.15 · Section 6.1

[Page 7](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L543)

Ordered collision sieve, product of two quotient sums and the width bound for each descending cover.

- [`Hom.Inj.Cover.Pins.width`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.cover.pins.width) · [InjectivePresentation.lean, line 20](../../lean/tensor-frontier/TensorFrontier/InjectivePresentation.lean#L20)
- [`Hom.Inj.Merge.expansion`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.merge.expansion) · [QuotientSum.lean, line 47](../../lean/tensor-frontier/TensorFrontier/QuotientSum.lean#L47)
- [`Hom.Inj.Merge.sieve`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.merge.sieve) · [CollisionQuotient.lean, line 82](../../lean/tensor-frontier/TensorFrontier/CollisionQuotient.lean#L82)

### XII.16 · Section 6.2

[Page 8](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.pdf#page=8) · [LaTeX](../../complexity-theory/graph-polynomials/papers/12-injective-polynomials.tex#L578)

The full permutation sum multiplies each injection by the two extension counts. Apply the independent deletion upper bound in paper XIII.

- [`Hom.Rectangular.Padding.matching`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.padding.matching) · [RectSubgraphs.lean, line 89](../../lean/tensor-frontier/TensorFrontier/RectSubgraphs.lean#L89)
- [`Hom.Rectangular.Padding.normalize`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.padding.normalize) · [RectNormalize.lean, line 69](../../lean/tensor-frontier/TensorFrontier/RectNormalize.lean#L69)

<a id="paper-13"></a>

## XIII · Deleting rows and columns in full-size subgraph polynomials

[Article](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### XIII.1 · Theorem 1.1

[Page 1](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=1) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L126)

Use rational evaluation and scalar cancellation. Comparability enters only in passing from orbit size to counting width.

- [`Hom.Inj.Saturated.Series.logic`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.series.logic) · [DeletionLogic.lean, line 71](../../lean/tensor-frontier/TensorFrontier/DeletionLogic.lean#L71)
- [`Hom.Rectangular.classification`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.classification) · [RectClassification.lean, line 45](../../lean/tensor-frontier/TensorFrontier/RectClassification.lean#L45)

### XIII.2 · Theorem 1.2

[Page 2](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L134)

Polynomial upper bounds for bounded deletions and lower bounds under the two simultaneous growth thresholds. The full version supplies spectral flats.

- [`Hom.Inj.Saturated.Series.Deletions.exact`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.series.deletions.exact) · [DeletionArithmetic.lean, line 49](../../lean/tensor-frontier/TensorFrontier/DeletionArithmetic.lean#L49)
- [`Hom.Inj.Saturated.Series.hard`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.series.hard) · [DeletionArithmetic.lean, line 69](../../lean/tensor-frontier/TensorFrontier/DeletionArithmetic.lean#L69)
- [`Results.deletion_hardness`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.deletion_hardness) · [ArithmeticResults.lean, line 77](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L77)

### XIII.3 · Proposition 2.1

[Page 2](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=2) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L192)

Branch factorization followed by the two extra names for a full row, or type interpolation and compilation.

- [`Hom.Inj.Saturated.thin_logic`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.thin_logic) · [DeletionLogic.lean, line 37](../../lean/tensor-frontier/TensorFrontier/DeletionLogic.lean#L37)
- [`Hom.Inj.Saturated.upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.upper) · [DeletionFormula.lean, line 76](../../lean/tensor-frontier/TensorFrontier/DeletionFormula.lean#L76)

### XIII.4 · Proposition 2.2

[Page 3](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L227)

One interpolation expression for all placements gives rigid total size with no aspect hypothesis.

- [`Hom.Rectangular.thin_symmetric`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.thin_symmetric) · [RectFeasible.lean, line 76](../../lean/tensor-frontier/TensorFrontier/RectFeasible.lean#L76)

### XIII.5 · Lemma 3.1

[Page 3](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=3) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L262)

The zero mixed differences are equivalent to dependence on one coordinate in each surviving rectangle.

- [`Hom.Inj.Saturated.thin_iff`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.thin_iff) · [MatrixDeletion.lean, line 46](../../lean/tensor-frontier/TensorFrontier/MatrixDeletion.lean#L46)

### XIII.6 · Lemma 3.2

[Page 4](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=4) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L282)

An empty multiplicity interval, isolation by Hamming distance and the reserve for references give the finite threshold.

- [`Hom.Inj.Saturated.layout_or_thin`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.layout_or_thin) · [ReservedSlots.lean, line 74](../../lean/tensor-frontier/TensorFrontier/ReservedSlots.lean#L74)

### XIII.7 · Proposition 4.2

[Page 5](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=5) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L400)

Four mask counts and signed corner sums give the array. Section 5 uses the diagonal table and inverse scaling to obtain the exact weighted clique.

- [`Hom.Inj.Saturated.clique_projection`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.clique_projection) · [SaturatedClique.lean, line 32](../../lean/tensor-frontier/TensorFrontier/SaturatedClique.lean#L32)

### XIII.8 · Proposition 5.1

[Page 6](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=6) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L447)

Colors d+2 with binary vectors as letters give the finite counting obstruction.

- [`Hom.Inj.Saturated.counting_forces_deletion`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.counting_forces_deletion) · [TypeObstruction.lean, line 79](../../lean/tensor-frontier/TensorFrontier/TypeObstruction.lean#L79)

### XIII.9 · Proposition 5.2

[Page 7](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=7) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L497)

The area bounds both degree and variables. The color count is fixed only after absorbing the costs into an exponent.

- [`Hom.Inj.Saturated.lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.inj.saturated.lower) · [SaturatedLower.lean, line 32](../../lean/tensor-frontier/TensorFrontier/SaturatedLower.lean#L32)
- [`Results.deletion_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-results.deletion_lower) · [ArithmeticResults.lean, line 70](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean#L70)

### XIII.10 · Proposition 6.1

[Page 8](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.pdf#page=8) · [LaTeX](../../complexity-theory/graph-polynomials/papers/13-saturated-patterns.tex#L557)

The square block has deletion number equal to its side. On a noncomparable schedule the test excludes all three presentation widths.

- [`Hom.Rectangular.Biclique.counterexample`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.biclique.counterexample) · [RectSchedule.lean, line 77](../../lean/tensor-frontier/TensorFrontier/RectSchedule.lean#L77)
- [`Hom.Rectangular.Biclique.deletion`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.biclique.deletion) · [RectBiclique.lean, line 63](../../lean/tensor-frontier/TensorFrontier/RectBiclique.lean#L63)
- [`Hom.Rectangular.Biclique.obstruction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.biclique.obstruction) · [RectPresentations.lean, line 61](../../lean/tensor-frontier/TensorFrontier/RectPresentations.lean#L61)
- [`Hom.Rectangular.unrestricted`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-hom.rectangular.unrestricted) · [RectPresentations.lean, line 69](../../lean/tensor-frontier/TensorFrontier/RectPresentations.lean#L69)

<a id="paper-14"></a>

## XIV · Cubic graph tensors with seven equal objectives

[Article](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### XIV.1 · Theorem 1.1

[Page 2](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=2) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L138)

Thirty disjoint pieces per block give the stated order. The external matching is the only query to the source.

- [`Cubic.Girth.construction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.construction) · [PlugGap.lean, line 92](../../lean/tensor-frontier/TensorFrontier/PlugGap.lean#L92)
- [`Cubic.Girth.one_query`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.one_query) · [PlugSimple.lean, line 70](../../lean/tensor-frontier/TensorFrontier/PlugSimple.lean#L70)

### XIV.2 · Equation 1.2

[Page 2](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=2) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L142)

Sum the terminal errors, then attain the upper bound with the lifted source cut.

- [`Cubic.Network.cat_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.cat_eq) · [CubicEquality.lean, line 80](../../lean/tensor-frontier/TensorFrontier/CubicEquality.lean#L80)
- [`Cubic.Network.cut_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.cut_eq) · [CubicEquality.lean, line 77](../../lean/tensor-frontier/TensorFrontier/CubicEquality.lean#L77)
- [`Cubic.Network.ptolemy_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.ptolemy_eq) · [CubicEquality.lean, line 83](../../lean/tensor-frontier/TensorFrontier/CubicEquality.lean#L83)

### XIV.3 · Lemma 2.2

[Page 3](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=3) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L213)

Four equal masses allow repeated labels. Use Ptolemy and the diameter inequality to round a point.

- [`Cubic.Valid.four`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.valid.four) · [FourMass.lean, line 44](../../lean/tensor-frontier/TensorFrontier/FourMass.lean#L44)
- [`Cubic.Valid.rounding`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.valid.rounding) · [DiameterRound.lean, line 55](../../lean/tensor-frontier/TensorFrontier/DiameterRound.lean#L55)

### XIV.4 · Section 3

[Page 3](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=3) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L231)

Two bipartite branches and an external matching give a simple triangle-free cubic graph by a local port rule.

- [`Cubic.Network.simple`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.simple) · [Inflation.lean, line 114](../../lean/tensor-frontier/TensorFrontier/Inflation.lean#L114)
- [`Cubic.Network.three`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.three) · [CubicNetwork.lean, line 48](../../lean/tensor-frontier/TensorFrontier/CubicNetwork.lean#L48)
- [`Cubic.Network.triangle_free`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.triangle_free) · [TriangleFree.lean, line 56](../../lean/tensor-frontier/TensorFrontier/TriangleFree.lean#L56)
- [`Cubic.local_reduction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.local_reduction) · [CubicGap.lean, line 35](../../lean/tensor-frontier/TensorFrontier/CubicGap.lean#L35)

### XIV.5 · Lemma 3.1

[Page 4](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=4) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L303)

Combine the apex and middle estimates with coefficients one sixth and one ninth. Ordinary edges are a special case of the route inequalities.

- [`Cubic.Girth.Branch.budget`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.branch.budget) · [RouteBudget.lean, line 79](../../lean/tensor-frontier/TensorFrontier/RouteBudget.lean#L79)
- [`Cubic.Valid.half_budget`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.valid.half_budget) · [TerminalCost.lean, line 94](../../lean/tensor-frontier/TensorFrontier/TerminalCost.lean#L94)

### XIV.6 · Section 4

[Page 5](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L351)

The summed branch bounds give the Ptolemy upper bound. Lifts of cuts attain the same value in all three objectives.

- [`Cubic.Girth.cat_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.cat_eq) · [PlugCut.lean, line 77](../../lean/tensor-frontier/TensorFrontier/PlugCut.lean#L77)
- [`Cubic.Girth.cut_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.cut_eq) · [PlugCut.lean, line 74](../../lean/tensor-frontier/TensorFrontier/PlugCut.lean#L74)
- [`Cubic.Girth.lifted`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.lifted) · [PlugCut.lean, line 60](../../lean/tensor-frontier/TensorFrontier/PlugCut.lean#L60)
- [`Cubic.Girth.ptolemy_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.ptolemy_eq) · [PlugCut.lean, line 80](../../lean/tensor-frontier/TensorFrontier/PlugCut.lean#L80)
- [`Cubic.Girth.upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.upper) · [PlugUpper.lean, line 69](../../lean/tensor-frontier/TensorFrontier/PlugUpper.lean#L69)

### XIV.7 · Lemma 4.1

[Page 5](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L365)

Distances from the first endpoint cancel in the sum over the two matchings. Adding the final edge gives the route.

- [`Cubic.Girth.Plug.route`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.plug.route) · [PlugCost.lean, line 94](../../lean/tensor-frontier/TensorFrontier/PlugCost.lean#L94)
- [`Cubic.Girth.Plug.via_matching`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.plug.via_matching) · [PlugCost.lean, line 67](../../lean/tensor-frontier/TensorFrontier/PlugCost.lean#L67)

### XIV.8 · Section 4.1

[Page 5](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L392)

The distinguished preimage of the empty word distinguishes the three neighbors and supplies increasing heights.

- [`Cubic.Girth.Words.rising`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.words.rising) · [RisingGraph.lean, line 82](../../lean/tensor-frontier/TensorFrontier/RisingGraph.lean#L82)
- [`Cubic.Girth.Words.simple`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.words.simple) · [RisingGraph.lean, line 77](../../lean/tensor-frontier/TensorFrontier/RisingGraph.lean#L77)

### XIV.9 · Proposition 4.2

[Page 5](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L419)

A set with two internal directions meets a piece with at most one exceptional vertex. This bounds the extended girth.

- [`Cubic.Girth.Large.egirth`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.large.egirth) · [NetworkGirth.lean, line 18](../../lean/tensor-frontier/TensorFrontier/NetworkGirth.lean#L18)
- [`Cubic.Girth.Plug.Rising.spread`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.plug.rising.spread) · [HeightBound.lean, line 21](../../lean/tensor-frontier/TensorFrontier/HeightBound.lean#L21)
- [`Cubic.Girth.high`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.high) · [PlugGirth.lean, line 115](../../lean/tensor-frontier/TensorFrontier/PlugGirth.lean#L115)

### XIV.10 · Lemma 5.1

[Page 6](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=6) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L442)

A two-sided indexing gives a factored matrix on products and a polynomial determinant test for the closure.

- [`Cubic.TwoSides.bound`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.twosides.bound) · [DiagonalMinor.lean, line 72](../../lean/tensor-frontier/TensorFrontier/DiagonalMinor.lean#L72)

### XIV.11 · Corollary 5.2

[Page 6](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=6) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L458)

The diagonal test has one binary string per crossing edge and survives changing coefficients and fields.

- [`Cubic.crossing_rank`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.crossing_rank) · [CrossingRank.lean, line 45](../../lean/tensor-frontier/TensorFrontier/CrossingRank.lean#L45)

### XIV.12 · Proposition 5.3

[Page 6](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=6) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L472)

Every cost between exact rank and arbitrary support-preserving border rank over the algebraic closure has the same infimum and limit, in both constructions.

- [`Cubic.Girth.dimension`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.dimension) · [PlugRanks.lean, line 80](../../lean/tensor-frontier/TensorFrontier/PlugRanks.lean#L80)
- [`Cubic.Girth.exact_value`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.exact_value) · [PlugGap.lean, line 76](../../lean/tensor-frontier/TensorFrontier/PlugGap.lean#L76)
- [`Cubic.Girth.exponents`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.exponents) · [PlugRanks.lean, line 70](../../lean/tensor-frontier/TensorFrontier/PlugRanks.lean#L70)
- [`Cubic.Girth.within`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.within) · [PlugRanks.lean, line 59](../../lean/tensor-frontier/TensorFrontier/PlugRanks.lean#L59)
- [`Cubic.Network.dimension`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.dimension) · [CubicRanks.lean, line 41](../../lean/tensor-frontier/TensorFrontier/CubicRanks.lean#L41)
- [`Cubic.Network.limit_of_within`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.limit_of_within) · [GraphLimits.lean, line 43](../../lean/tensor-frontier/TensorFrontier/GraphLimits.lean#L43)
- [`Cubic.Network.limits`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.limits) · [GraphLimits.lean, line 64](../../lean/tensor-frontier/TensorFrontier/GraphLimits.lean#L64)
- [`Cubic.Network.rank_eq`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.rank_eq) · [CubicLower.lean, line 56](../../lean/tensor-frontier/TensorFrontier/CubicLower.lean#L56)
- [`Cubic.Network.rank_exponents`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.rank_exponents) · [CubicRanks.lean, line 31](../../lean/tensor-frontier/TensorFrontier/CubicRanks.lean#L31)

### XIV.13 · Lemma 6.1

[Page 7](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=7) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L509)

A single-vertex flip in the cubic multigraph forces at least two crossing ports at each vertex.

- [`Cubic.Network.dense`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.dense) · [CutDensity.lean, line 72](../../lean/tensor-frontier/TensorFrontier/CutDensity.lean#L72)

### XIV.14 · Proposition 6.2

[Page 7](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.pdf#page=7) · [LaTeX](../../complexity-theory/approximation/papers/14-cubic-graph-tensors.tex#L518)

Use the two explicit strict comparisons for the ratio 152/151 minus 1/10000. The second tolerance depends on the fixed girth.

- [`Cubic.Girth.estimate`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.estimate) · [PlugGap.lean, line 39](../../lean/tensor-frontier/TensorFrontier/PlugGap.lean#L39)
- [`Cubic.Girth.gap`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.gap) · [PlugGap.lean, line 103](../../lean/tensor-frontier/TensorFrontier/PlugGap.lean#L103)
- [`Cubic.Girth.positive`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.girth.positive) · [PlugGap.lean, line 32](../../lean/tensor-frontier/TensorFrontier/PlugGap.lean#L32)
- [`Cubic.Network.gap`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.gap) · [CubicGap.lean, line 77](../../lean/tensor-frontier/TensorFrontier/CubicGap.lean#L77)
- [`Cubic.Network.relative`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.relative) · [CubicGap.lean, line 58](../../lean/tensor-frontier/TensorFrontier/CubicGap.lean#L58)
- [`Cubic.gap_constants`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.gap_constants) · [CubicGap.lean, line 46](../../lean/tensor-frontier/TensorFrontier/CubicGap.lean#L46)

<a id="paper-15"></a>

## XV · Transferring cut gaps to succinct graph tensor problems

[Article](../../complexity-theory/approximation/papers/15-gap-reductions.pdf) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### XV.1 · Lemma 2.1

[Page 3](../../complexity-theory/approximation/papers/15-gap-reductions.pdf#page=3) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex#L206)

Rename emissions without changing the run or budget, retaining every successful random tape.

- [`Cubic.Hardness.Machine.eval_rename`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.machine.eval_rename) · [WordMachine.lean, line 71](../../lean/tensor-frontier/TensorFrontier/WordMachine.lean#L71)
- [`Cubic.Hardness.Machine.run_rename`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.machine.run_rename) · [WordMachine.lean, line 60](../../lean/tensor-frontier/TensorFrontier/WordMachine.lean#L60)
- [`Cubic.Hardness.NPHard.map`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.nphard.map) · [WordMachine.lean, line 108](../../lean/tensor-frontier/TensorFrontier/WordMachine.lean#L108)
- [`Cubic.Hardness.Poly.rename`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.poly.rename) · [WordMachine.lean, line 82](../../lean/tensor-frontier/TensorFrontier/WordMachine.lean#L82)
- [`Cubic.Hardness.RandomHard.map`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.randomhard.map) · [RandomReduction.lean, line 32](../../lean/tensor-frontier/TensorFrontier/RandomReduction.lean#L32)

### XV.2 · Lemma 2.2

[Page 3](../../complexity-theory/approximation/papers/15-gap-reductions.pdf#page=3) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex#L221)

Simulation by parked left-stack cells with a reversed output buffer. The second time bound is required only on promised words.

- [`Cubic.Hardness.Machine.eval_pipe`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.machine.eval_pipe) · [RunWords.lean, line 49](../../lean/tensor-frontier/TensorFrontier/RunWords.lean#L49)
- [`Cubic.Hardness.NPHard.post`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.nphard.post) · [WordReduction.lean, line 20](../../lean/tensor-frontier/TensorFrontier/WordReduction.lean#L20)

### XV.3 · Lemma 3.1

[Page 4](../../complexity-theory/approximation/papers/15-gap-reductions.pdf#page=4) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex#L281)

Separate tags recover the unary count and the two positive numeral fields. Table entries recover all mates.

- [`Cubic.Hardness.block_inj`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.block_inj) · [PortEncoding.lean, line 31](../../lean/tensor-frontier/TensorFrontier/PortEncoding.lean#L31)
- [`Cubic.Hardness.count_size`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.count_size) · [MatrixWords.lean, line 55](../../lean/tensor-frontier/TensorFrontier/MatrixWords.lean#L55)
- [`Cubic.Hardness.low_pos`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.low_pos) · [MatrixWords.lean, line 30](../../lean/tensor-frontier/TensorFrontier/MatrixWords.lean#L30)
- [`Cubic.Hardness.matching`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.matching) · [PortEncoding.lean, line 38](../../lean/tensor-frontier/TensorFrontier/PortEncoding.lean#L38)
- [`Cubic.Hardness.matrix_inj`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.matrix_inj) · [PortEncoding.lean, line 25](../../lean/tensor-frontier/TensorFrontier/PortEncoding.lean#L25)
- [`Cubic.Hardness.recover`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.recover) · [MatrixWords.lean, line 60](../../lean/tensor-frontier/TensorFrontier/MatrixWords.lean#L60)

### XV.4 · Lemma 3.2

[Page 4](../../complexity-theory/approximation/papers/15-gap-reductions.pdf#page=4) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex#L293)

The diagonal bit distinguishes local edges. Otherwise the scheme consults one source relation and applies a fixed pin.

- [`Cubic.Hardness.Scheme.translate`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.scheme.translate) · [PortEncoding.lean, line 79](../../lean/tensor-frontier/TensorFrontier/PortEncoding.lean#L79)
- [`Cubic.Hardness.large_word`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.large_word) · [PortSchemes.lean, line 48](../../lean/tensor-frontier/TensorFrontier/PortSchemes.lean#L48)
- [`Cubic.Hardness.small_word`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.small_word) · [PortSchemes.lean, line 25](../../lean/tensor-frontier/TensorFrontier/PortSchemes.lean#L25)

### XV.5 · Section 3.1

[Page 4](../../complexity-theory/approximation/papers/15-gap-reductions.pdf#page=4) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex#L316)

Cubic source and target promises are disjoint. The numerical source has distinct deterministic and randomized implications, and any fixed gap gives a positive tolerance.

- [`Cubic.Hardness.any_constant_gap`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.any_constant_gap) · [FixedGap.lean, line 53](../../lean/tensor-frontier/TensorFrontier/FixedGap.lean#L53)
- [`Cubic.Hardness.fixed_disjoint`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.fixed_disjoint) · [TransferRatio.lean, line 72](../../lean/tensor-frontier/TensorFrontier/TransferRatio.lean#L72)
- [`Cubic.Hardness.general_girth_map`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.general_girth_map) · [FixedGap.lean, line 37](../../lean/tensor-frontier/TensorFrontier/FixedGap.lean#L37)
- [`Cubic.Hardness.general_triangle_map`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.general_triangle_map) · [FixedGap.lean, line 27](../../lean/tensor-frontier/TensorFrontier/FixedGap.lean#L27)
- [`Cubic.Hardness.girth_hard`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.girth_hard) · [CubicHardness.lean, line 94](../../lean/tensor-frontier/TensorFrontier/CubicHardness.lean#L94)
- [`Cubic.Hardness.girth_map`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.girth_map) · [CubicHardness.lean, line 70](../../lean/tensor-frontier/TensorFrontier/CubicHardness.lean#L70)
- [`Cubic.Hardness.girth_random`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.girth_random) · [RandomReduction.lean, line 48](../../lean/tensor-frontier/TensorFrontier/RandomReduction.lean#L48)
- [`Cubic.Hardness.girth_unique`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.girth_unique) · [CubicHardness.lean, line 39](../../lean/tensor-frontier/TensorFrontier/CubicHardness.lean#L39)
- [`Cubic.Hardness.preserved`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.preserved) · [TransferRatio.lean, line 40](../../lean/tensor-frontier/TensorFrontier/TransferRatio.lean#L40)
- [`Cubic.Hardness.small_step`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.small_step) · [TransferRatio.lean, line 23](../../lean/tensor-frontier/TensorFrontier/TransferRatio.lean#L23)
- [`Cubic.Hardness.source_disjoint`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.source_disjoint) · [CutPromise.lean, line 30](../../lean/tensor-frontier/TensorFrontier/CutPromise.lean#L30)
- [`Cubic.Hardness.target_disjoint`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.target_disjoint) · [CutPromise.lean, line 87](../../lean/tensor-frontier/TensorFrontier/CutPromise.lean#L87)
- [`Cubic.Hardness.triangle_hard`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.triangle_hard) · [CubicHardness.lean, line 91](../../lean/tensor-frontier/TensorFrontier/CubicHardness.lean#L91)
- [`Cubic.Hardness.triangle_map`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.triangle_map) · [CubicHardness.lean, line 55](../../lean/tensor-frontier/TensorFrontier/CubicHardness.lean#L55)
- [`Cubic.Hardness.triangle_random`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.triangle_random) · [RandomReduction.lean, line 45](../../lean/tensor-frontier/TensorFrontier/RandomReduction.lean#L45)
- [`Cubic.Hardness.triangle_unique`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.triangle_unique) · [CubicHardness.lean, line 36](../../lean/tensor-frontier/TensorFrontier/CubicHardness.lean#L36)

### XV.6 · Lemma 4.1

[Page 5](../../complexity-theory/approximation/papers/15-gap-reductions.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex#L374)

Used ports determine the degree bounds. The doubled maximum cut is attained by complementary layers. Table injectivity and translation are local.

- [`Cubic.Hardness.Paired.packed_inj`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.packed_inj) · [DoubleWord.lean, line 47](../../lean/tensor-frontier/TensorFrontier/DoubleWord.lean#L47)
- [`Cubic.Hardness.Paired.source_inj`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.source_inj) · [DoubleWord.lean, line 26](../../lean/tensor-frontier/TensorFrontier/DoubleWord.lean#L26)
- [`Cubic.Hardness.Paired.source_unique`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.source_unique) · [SubcubicGap.lean, line 26](../../lean/tensor-frontier/TensorFrontier/SubcubicGap.lean#L26)
- [`Cubic.Hardness.Paired.translate`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.translate) · [DoubleWord.lean, line 82](../../lean/tensor-frontier/TensorFrontier/DoubleWord.lean#L82)
- [`Cubic.Subcubic.cut_formula`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.subcubic.cut_formula) · [DoubleCut.lean, line 29](../../lean/tensor-frontier/TensorFrontier/DoubleCut.lean#L29)
- [`Cubic.Subcubic.regularization`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.subcubic.regularization) · [DoubleCut.lean, line 65](../../lean/tensor-frontier/TensorFrontier/DoubleCut.lean#L65)
- [`Cubic.Subcubic.total_lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.subcubic.total_lower) · [Subcubic.lean, line 53](../../lean/tensor-frontier/TensorFrontier/Subcubic.lean#L53)
- [`Cubic.Subcubic.total_upper`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.subcubic.total_upper) · [Subcubic.lean, line 60](../../lean/tensor-frontier/TensorFrontier/Subcubic.lean#L60)

### XV.7 · Proposition 4.2

[Page 5](../../complexity-theory/approximation/papers/15-gap-reductions.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex#L396)

Double the input before the replacement. Bound the result by the degree sum times the offset factor. Both comparisons use the same rational interior thresholds.

- [`Cubic.Hardness.Paired.bounded`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.bounded) · [SubcubicGap.lean, line 57](../../lean/tensor-frontier/TensorFrontier/SubcubicGap.lean#L57)
- [`Cubic.Hardness.Paired.deterministic`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.deterministic) · [SubcubicHardness.lean, line 31](../../lean/tensor-frontier/TensorFrontier/SubcubicHardness.lean#L31)
- [`Cubic.Hardness.Paired.girth_hardness`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.girth_hardness) · [PairedTarget.lean, line 77](../../lean/tensor-frontier/TensorFrontier/PairedTarget.lean#L77)
- [`Cubic.Hardness.Paired.integral_overhead`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.integral_overhead) · [SubcubicHardness.lean, line 27](../../lean/tensor-frontier/TensorFrontier/SubcubicHardness.lean#L27)
- [`Cubic.Hardness.Paired.rational_error`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.rational_error) · [SubcubicHardness.lean, line 23](../../lean/tensor-frontier/TensorFrontier/SubcubicHardness.lean#L23)
- [`Cubic.Hardness.Paired.rational_test`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.rational_test) · [SubcubicHardness.lean, line 18](../../lean/tensor-frontier/TensorFrontier/SubcubicHardness.lean#L18)
- [`Cubic.Hardness.Paired.reduction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.reduction) · [PairedTarget.lean, line 39](../../lean/tensor-frontier/TensorFrontier/PairedTarget.lean#L39)
- [`Cubic.Hardness.Paired.separate`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.separate) · [SubcubicGap.lean, line 66](../../lean/tensor-frontier/TensorFrontier/SubcubicGap.lean#L66)
- [`Cubic.Hardness.Paired.triangle_hardness`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.triangle_hardness) · [PairedTarget.lean, line 59](../../lean/tensor-frontier/TensorFrontier/PairedTarget.lean#L59)
- [`Cubic.Hardness.Paired.unique`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.paired.unique) · [PairedTarget.lean, line 26](../../lean/tensor-frontier/TensorFrontier/PairedTarget.lean#L26)

### XV.8 · Section 4.1

[Page 5](../../complexity-theory/approximation/papers/15-gap-reductions.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex#L425)

Fix the copy number after the tolerance. Copy and layer are in the same block. The fixed additive promise has disjoint answers and a rational comparison.

- [`Cubic.Hardness.Additive.any_additive_error`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.any_additive_error) · [AbsoluteError.lean, line 21](../../lean/tensor-frontier/TensorFrontier/AbsoluteError.lean#L21)
- [`Cubic.Hardness.Additive.girth_reduction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.girth_reduction) · [AdditiveGap.lean, line 86](../../lean/tensor-frontier/TensorFrontier/AdditiveGap.lean#L86)
- [`Cubic.Hardness.Additive.rational_comparison`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.rational_comparison) · [AbsoluteError.lean, line 17](../../lean/tensor-frontier/TensorFrontier/AbsoluteError.lean#L17)
- [`Cubic.Hardness.Additive.table_inj`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.table_inj) · [CopyWords.lean, line 19](../../lean/tensor-frontier/TensorFrontier/CopyWords.lean#L19)
- [`Cubic.Hardness.Additive.transfer`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.transfer) · [AdditiveGap.lean, line 48](../../lean/tensor-frontier/TensorFrontier/AdditiveGap.lean#L48)
- [`Cubic.Hardness.Additive.transform`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.transform) · [CopyWords.lean, line 32](../../lean/tensor-frontier/TensorFrontier/CopyWords.lean#L32)
- [`Cubic.Hardness.Additive.triangle_reduction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.triangle_reduction) · [AdditiveGap.lean, line 65](../../lean/tensor-frontier/TensorFrontier/AdditiveGap.lean#L65)
- [`Cubic.Hardness.Additive.unique_answer`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.unique_answer) · [AdditiveGap.lean, line 29](../../lean/tensor-frontier/TensorFrontier/AdditiveGap.lean#L29)

### XV.9 · Lemma 4.3

[Page 5](../../complexity-theory/approximation/papers/15-gap-reductions.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/15-gap-reductions.tex#L434)

Copies multiply the cut and offset before replacement. Division tolerates the larger error proportional to the source order.

- [`Cubic.Hardness.Additive.amplify`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.amplify) · [CutCopies.lean, line 85](../../lean/tensor-frontier/TensorFrontier/CutCopies.lean#L85)
- [`Cubic.Hardness.Additive.copies_amount`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.copies_amount) · [CutCopies.lean, line 54](../../lean/tensor-frontier/TensorFrontier/CutCopies.lean#L54)
- [`Cubic.Hardness.Additive.room`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.room) · [CutCopies.lean, line 62](../../lean/tensor-frontier/TensorFrontier/CutCopies.lean#L62)
- [`Cubic.Hardness.Additive.scale_exists`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.additive.scale_exists) · [CutCopies.lean, line 77](../../lean/tensor-frontier/TensorFrontier/CutCopies.lean#L77)
- [`Cubic.Network.copies_cut`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.copies_cut) · [CutCopies.lean, line 37](../../lean/tensor-frontier/TensorFrontier/CutCopies.lean#L37)
- [`Cubic.Network.copies_value`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.network.copies_value) · [CutCopies.lean, line 32](../../lean/tensor-frontier/TensorFrontier/CutCopies.lean#L32)

<a id="paper-16"></a>

## XVI · From four-bit parity to sharp cut values on cubic networks

[Article](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### XVI.1 · Theorem 1.1

[Page 1](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=1) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L115)

Use two distinct header multipliers to obtain the same strict threshold. A fixed size cutoff absorbs additive allowances on the image.

- [`Cubic.Parity.Bounded.numerical`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.bounded.numerical) · [ParityHardness.lean, line 53](../../lean/tensor-frontier/TensorFrontier/ParityHardness.lean#L53)
- [`Cubic.Parity.long_compare`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.long_compare) · [ParityThreshold.lean, line 72](../../lean/tensor-frontier/TensorFrontier/ParityThreshold.lean#L72)
- [`Cubic.Parity.short_compare`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.short_compare) · [ParityThreshold.lean, line 58](../../lean/tensor-frontier/TensorFrontier/ParityThreshold.lean#L58)
- [`Cubic.Parity.strengthen`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.strengthen) · [JointTolerance.lean, line 45](../../lean/tensor-frontier/TensorFrontier/JointTolerance.lean#L45)

### XVI.2 · Lemma 2.1

[Page 2](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=2) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L157)

Sum over repetition labels and use the constant assignment to attain the upper bound.

- [`Cubic.Parity.Bounded.lower`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.bounded.lower) · [OccurrenceScore.lean, line 46](../../lean/tensor-frontier/TensorFrontier/OccurrenceScore.lean#L46)
- [`Cubic.Parity.Bounded.sound`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.bounded.sound) · [OccurrenceScore.lean, line 51](../../lean/tensor-frontier/TensorFrontier/OccurrenceScore.lean#L51)
- [`Cubic.Parity.Bounded.sum_scores`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.bounded.sum_scores) · [OccurrenceScore.lean, line 39](../../lean/tensor-frontier/TensorFrontier/OccurrenceScore.lean#L39)

### XVI.3 · Lemma 3.1

[Page 2](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=2) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L194)

For every spaced single cycle a marked crossing record fixes the coloring and a checker preimage. Bound the union of bad matchings.

- [`Cubic.Parity.Amp.Rim.matching`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.amp.rim.matching) · [RimExpansion.lean, line 50](../../lean/tensor-frontier/TensorFrontier/RimExpansion.lean#L50)

### XVI.4 · Equation 3.2

[Page 3](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=3) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L240)

Two shifts, paired factorial terms and the geometric series control the union bound.

- [`Cubic.Parity.Amp.ratio`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.amp.ratio) · [RimRatio.lean, line 63](../../lean/tensor-frontier/TensorFrontier/RimRatio.lean#L63)

### XVI.5 · Proposition 3.2

[Page 3](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=3) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L263)

Twelve checkers per contact give alternating shores for every slot set of size at least 100. For 4r slots this needs r at least 25.

- [`Cubic.Parity.Amp.amplifier`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.amp.amplifier) · [Amplifier.lean, line 39](../../lean/tensor-frontier/TensorFrontier/Amplifier.lean#L39)
- [`Cubic.Parity.twelve`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.twelve) · [WheelCut.lean, line 35](../../lean/tensor-frontier/TensorFrontier/WheelCut.lean#L35)

### XVI.6 · Lemma 3.3

[Page 4](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=4) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L282)

The shore adjustment complements every internal crossing and pays for the changed external pins.

- [`Cubic.Parity.Wheel.rounding`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.wheel.rounding) · [WheelCut.lean, line 76](../../lean/tensor-frontier/TensorFrontier/WheelCut.lean#L76)

### XVI.7 · Lemma 4.1

[Page 4](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=4) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L326)

Four cyclic words of each length and the sixteen signed cross edges give the exact upper bound and an attaining coloring.

- [`Cubic.Parity.test_maximum`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.test_maximum) · [ParityGate.lean, line 63](../../lean/tensor-frontier/TensorFrontier/ParityGate.lean#L63)

### XVI.8 · Theorem 4.2

[Page 5](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L386)

Count the wheel and test points. Rounding bounds the cut above and consistent wheel assignments attain the value.

- [`Cubic.Parity.Form.card_points`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.form.card_points) · [ParitySystem.lean, line 38](../../lean/tensor-frontier/TensorFrontier/ParitySystem.lean#L38)
- [`Cubic.Parity.Form.maximum`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.form.maximum) · [ParityMaximum.lean, line 44](../../lean/tensor-frontier/TensorFrontier/ParityMaximum.lean#L44)

### XVI.9 · Proposition 5.1

[Page 6](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=6) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L449)

The repeated occurrence exchange and the exact endpoint relation are fixed substitutions. Repeat counts divisible by the factorial can exceed any cutoff.

- [`Cubic.Parity.Bounded.compile`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.bounded.compile) · [OccurrenceWord.lean, line 56](../../lean/tensor-frontier/TensorFrontier/OccurrenceWord.lean#L56)
- [`Cubic.Parity.Bounded.regularize`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.bounded.regularize) · [OccurrenceGap.lean, line 58](../../lean/tensor-frontier/TensorFrontier/OccurrenceGap.lean#L58)
- [`Cubic.Parity.Form.translated`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.form.translated) · [ParityProgram.lean, line 48](../../lean/tensor-frontier/TensorFrontier/ParityProgram.lean#L48)

### XVI.10 · Proposition 6.1

[Page 6](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=6) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L482)

The sized and size-restricted intermediate promises use order 144 times the equation count.

- [`Cubic.Parity.large_hard`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.large_hard) · [LargeParity.lean, line 19](../../lean/tensor-frontier/TensorFrontier/LargeParity.lean#L19)
- [`Cubic.Parity.sized_hard`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.sized_hard) · [ParityThreshold.lean, line 47](../../lean/tensor-frontier/TensorFrontier/ParityThreshold.lean#L47)

### XVI.11 · Section 6.1

[Page 7](../../complexity-theory/approximation/papers/16-parity-and-cuts.pdf#page=7) · [LaTeX](../../complexity-theory/approximation/papers/16-parity-and-cuts.tex#L545)

The direct cubic ratio needs the separate six-checker existence premise and arbitrarily large hard regular instances.

- [`Cubic.Parity.Bounded.six_checker`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.bounded.six_checker) · [OccurrenceGap.lean, line 71](../../lean/tensor-frontier/TensorFrontier/OccurrenceGap.lean#L71)
- [`Cubic.Parity.cubic`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.cubic) · [DeterministicParity.lean, line 51](../../lean/tensor-frontier/TensorFrontier/DeterministicParity.lean#L51)
- [`Cubic.Parity.deterministic`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.deterministic) · [DeterministicParity.lean, line 57](../../lean/tensor-frontier/TensorFrontier/DeterministicParity.lean#L57)
- [`Cubic.Parity.direct`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.direct) · [DeterministicParity.lean, line 31](../../lean/tensor-frontier/TensorFrontier/DeterministicParity.lean#L31)

<a id="paper-17"></a>

## XVII · From bounded-degree projection games to cubic graph tensors

[Article](../../complexity-theory/approximation/papers/17-projection-games.pdf) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex) · [Index](#concordance-of-the-papers-and-formal-results)

### XVII.1 · Section 1

[Page 1](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=1) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L89)

Definitions of the edge-list promise and the external source hypothesis. These entries are definitions, with hardness an explicit premise.

- [`Cubic.Parity.Projection.EdgeList.Source`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.source) · [EdgeSource.lean, line 64](../../lean/tensor-frontier/TensorFrontier/EdgeSource.lean#L64)
- [`Cubic.Parity.Projection.EdgeList.problem`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.problem) · [EdgeSource.lean, line 60](../../lean/tensor-frontier/TensorFrontier/EdgeSource.lean#L60)

### XVII.2 · Theorem 1.1

[Page 2](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=2) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L136)

The same seven separate decisions follow from any of three stated source representations. The relative, joint and constant additive versions use the same targets.

- [`Cubic.Parity.Projection.BoundedCover.accuracy`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.boundedcover.accuracy) · [CoverAccuracy.lean, line 31](../../lean/tensor-frontier/TensorFrontier/CoverAccuracy.lean#L31)
- [`Cubic.Parity.Projection.BoundedCover.additive`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.boundedcover.additive) · [CoverAccuracy.lean, line 37](../../lean/tensor-frontier/TensorFrontier/CoverAccuracy.lean#L37)
- [`Cubic.Parity.Projection.BoundedCover.numerical`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.boundedcover.numerical) · [CoverAccuracy.lean, line 26](../../lean/tensor-frontier/TensorFrontier/CoverAccuracy.lean#L26)
- [`Cubic.Parity.Projection.EdgeList.Source.accuracy`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.source.accuracy) · [EdgeAccuracy.lean, line 22](../../lean/tensor-frontier/TensorFrontier/EdgeAccuracy.lean#L22)
- [`Cubic.Parity.Projection.EdgeList.Source.additive`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.source.additive) · [EdgeAccuracy.lean, line 28](../../lean/tensor-frontier/TensorFrontier/EdgeAccuracy.lean#L28)
- [`Cubic.Parity.Projection.EdgeList.Source.numerical`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.source.numerical) · [EdgeAccuracy.lean, line 17](../../lean/tensor-frontier/TensorFrontier/EdgeAccuracy.lean#L17)
- [`Cubic.Parity.Projection.accuracy`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.accuracy) · [ProjectionAccuracy.lean, line 53](../../lean/tensor-frontier/TensorFrontier/ProjectionAccuracy.lean#L53)
- [`Cubic.Parity.Projection.additive`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.additive) · [ProjectionAccuracy.lean, line 65](../../lean/tensor-frontier/TensorFrontier/ProjectionAccuracy.lean#L65)
- [`Cubic.Parity.Projection.numerical`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.numerical) · [ProjectionGap.lean, line 71](../../lean/tensor-frontier/TensorFrontier/ProjectionGap.lean#L71)

### XVII.3 · Section 2

[Page 2](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=2) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L174)

Port ranks count earlier matching records, yielding a bijection on each side, with equivalent labeling promises.

- [`Cubic.Parity.Projection.EdgeList.Ports.bijective`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.ports.bijective) · [EdgePorts.lean, line 78](../../lean/tensor-frontier/TensorFrontier/EdgePorts.lean#L78)
- [`Cubic.Parity.Projection.EdgeList.correct`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.correct) · [EdgeInterpretation.lean, line 43](../../lean/tensor-frontier/TensorFrontier/EdgeInterpretation.lean#L43)

### XVII.4 · Lemma 2.1

[Page 2](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=2) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L176)

Inclusions and retractions lift perfect labelings and preserve low-case soundness when padding.

- [`Cubic.Parity.Projection.EdgeList.fixed_hard`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.fixed_hard) · [EdgeAlphabet.lean, line 72](../../lean/tensor-frontier/TensorFrontier/EdgeAlphabet.lean#L72)

### XVII.5 · Lemma 2.2

[Page 3](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=3) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L211)

Filter by headers, recover views, and transfer endpoint labels along incidence classes to exclude conflicting answers.

- [`Cubic.Parity.Projection.Game.incompatible`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.game.incompatible) · [GameValidity.lean, line 46](../../lean/tensor-frontier/TensorFrontier/GameValidity.lean#L46)
- [`Cubic.Parity.Projection.Game.recover_view`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.game.recover_view) · [RecoverGame.lean, line 57](../../lean/tensor-frontier/TensorFrontier/RecoverGame.lean#L57)
- [`Cubic.Parity.Projection.cover_unique`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.cover_unique) · [PlainCover.lean, line 64](../../lean/tensor-frontier/TensorFrontier/PlainCover.lean#L64)

### XVII.6 · Lemma 2.3

[Page 3](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=3) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L228)

Stack implementation of alternating passes with a header. Counting the final halt gives the two quadratic row computations.

- [`Cubic.Hardness.Rows.Rule.quadratic`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.rows.rule.quadratic) · [EdgeQuadratic.lean, line 52](../../lean/tensor-frontier/TensorFrontier/EdgeQuadratic.lean#L52)
- [`Cubic.Hardness.Sweeper.eval`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.sweeper.eval) · [EdgeExecution.lean, line 82](../../lean/tensor-frontier/TensorFrontier/EdgeExecution.lean#L82)

### XVII.7 · Proposition 2.4

[Page 3](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=3) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L272)

Two bounded-time machines annotate and read the views. Their deterministic output and the unpadded uniqueness proof give disjointness.

- [`Cubic.Parity.Projection.EdgeList.Source.bounded`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.source.bounded) · [EdgeBridge.lean, line 57](../../lean/tensor-frontier/TensorFrontier/EdgeBridge.lean#L57)
- [`Cubic.Parity.Projection.EdgeList.annotation_time`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.annotation_time) · [EdgeAnnotate.lean, line 74](../../lean/tensor-frontier/TensorFrontier/EdgeAnnotate.lean#L74)
- [`Cubic.Parity.Projection.EdgeList.correct_view`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.correct_view) · [EdgeConvert.lean, line 39](../../lean/tensor-frontier/TensorFrontier/EdgeConvert.lean#L39)
- [`Cubic.Parity.Projection.EdgeList.disjoint`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.disjoint) · [EdgeBridge.lean, line 53](../../lean/tensor-frontier/TensorFrontier/EdgeBridge.lean#L53)
- [`Cubic.Parity.Projection.EdgeList.table_time`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.edgelist.table_time) · [EdgeConvert.lean, line 78](../../lean/tensor-frontier/TensorFrontier/EdgeConvert.lean#L78)

### XVII.8 · Lemma 3.1

[Page 4](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=4) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L310)

Scale the predecessor numeral with finite carry. A nonempty list of tags repeats each row in linear time, giving all expanded instances.

- [`Cubic.Hardness.Tabulate.linear`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.tabulate.linear) · [TableProgram.lean, line 20](../../lean/tensor-frontier/TensorFrontier/TableProgram.lean#L20)
- [`Cubic.Hardness.Tabulate.product`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.hardness.tabulate.product) · [HeaderScale.lean, line 59](../../lean/tensor-frontier/TensorFrontier/HeaderScale.lean#L59)
- [`Cubic.Parity.Projection.Game.expand_time`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.game.expand_time) · [GameExpansion.lean, line 35](../../lean/tensor-frontier/TensorFrontier/GameExpansion.lean#L35)
- [`Cubic.Parity.Projection.padding`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.padding) · [CoverAccuracy.lean, line 18](../../lean/tensor-frontier/TensorFrontier/CoverAccuracy.lean#L18)
- [`Cubic.Parity.Projection.precompute`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.precompute) · [PlainCover.lean, line 50](../../lean/tensor-frontier/TensorFrontier/PlainCover.lean#L50)

### XVII.9 · Lemma 4.1

[Page 5](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L367)

Coordinate tables cancel all bits except the noise bit and the leading one.

- [`Cubic.Parity.Projection.query_complete`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.query_complete) · [TruthTable.lean, line 28](../../lean/tensor-frontier/TensorFrontier/TruthTable.lean#L28)

### XVII.10 · Equation 4.2

[Page 5](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L390)

The character kernel gives pointwise sign inversion and sum of squared coefficients equal to one.

- [`Cubic.Parity.Projection.inversion`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.inversion) · [WalshTable.lean, line 17](../../lean/tensor-frontier/TensorFrontier/WalshTable.lean#L17)
- [`Cubic.Parity.Projection.parseval`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.parseval) · [WalshTable.lean, line 27](../../lean/tensor-frontier/TensorFrontier/WalshTable.lean#L27)

### XVII.11 · Lemma 4.2

[Page 5](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L399)

Walsh expansion on the fourth query with the parity of every projection fiber and independent noise gives the bias.

- [`Cubic.Parity.Projection.bias`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.bias) · [QueryBias.lean, line 54](../../lean/tensor-frontier/TensorFrontier/QueryBias.lean#L54)

### XVII.12 · Lemma 4.3

[Page 5](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=5) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L434)

An odd mask projects to a nonempty mask and pays for its bias by the independent match weight.

- [`Cubic.Parity.Projection.query_bound`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.query_bound) · [QuerySound.lean, line 29](../../lean/tensor-frontier/TensorFrontier/QuerySound.lean#L29)

### XVII.13 · Lemma 4.4

[Page 6](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=6) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L453)

Maximize against destination weights at each source, then against the chosen sources at each destination.

- [`Cubic.Parity.Projection.pure_labels`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.pure_labels) · [ChooseLabels.lean, line 41](../../lean/tensor-frontier/TensorFrontier/ChooseLabels.lean#L41)

### XVII.14 · Proposition 4.5

[Page 6](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=6) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L468)

Sum the single-edge bounds, using one labeling and the numerical soundness fraction.

- [`Cubic.Parity.Projection.Game.completeness`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.game.completeness) · [ProjectionGame.lean, line 45](../../lean/tensor-frontier/TensorFrontier/ProjectionGame.lean#L45)
- [`Cubic.Parity.Projection.Game.soundness`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.game.soundness) · [ProjectionGame.lean, line 54](../../lean/tensor-frontier/TensorFrontier/ProjectionGame.lean#L54)

### XVII.15 · Section 5

[Page 6](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=6) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L480)

Enumeration with multiplicities turns the acceptance sum into an exact equation count for each assignment.

- [`Cubic.Parity.Projection.Game.perfect_fraction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.game.perfect_fraction) · [ProjectionWord.lean, line 26](../../lean/tensor-frontier/TensorFrontier/ProjectionWord.lean#L26)
- [`Cubic.Parity.Projection.Game.small_fraction`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.game.small_fraction) · [ProjectionWord.lean, line 32](../../lean/tensor-frontier/TensorFrontier/ProjectionWord.lean#L32)

### XVII.16 · Proposition 5.2

[Page 7](../../complexity-theory/approximation/papers/17-projection-games.pdf#page=7) · [LaTeX](../../complexity-theory/approximation/papers/17-projection-games.tex#L526)

The three local indices produce all fields of the padded parity word. The bit occurrence bound precedes the choice of padding.

- [`Cubic.Parity.Projection.Game.translate`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.game.translate) · [ProjectionWord.lean, line 17](../../lean/tensor-frontier/TensorFrontier/ProjectionWord.lean#L17)
- [`Cubic.Parity.Projection.parity`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.parity) · [ProjectionGap.lean, line 60](../../lean/tensor-frontier/TensorFrontier/ProjectionGap.lean#L60)
- [`Cubic.Parity.Projection.reduce`](../../lean/tensor-frontier/docs/THEOREMS.md#theorem-cubic.parity.projection.reduce) · [ProjectionGap.lean, line 45](../../lean/tensor-frontier/TensorFrontier/ProjectionGap.lean#L45)
