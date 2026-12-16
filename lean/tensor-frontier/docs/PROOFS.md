# A guide to the proofs

This guide follows the questions in the research notes. The identifiers in parentheses refer to the draft collection. Start with [the theorem types](THEOREMS.md) to check the exact quantifiers and [the references](../REFERENCES.md) for the relationship with published work.

## Tensor geometry

### The rank convention

A coefficient array has one finite index type per party. A term in a rank decomposition is a product of one local function per party. In a power, each party receives a tuple of copies of its own index. If $R_s$ is the minimum rank of the $s$-th power, the exponent in base $d$ is the infimum over all positive $s$ and valid positive costs $r$ of $\log_d(r)/s$.

[RankBasis](../TensorFrontier/RankBasis.lean) constructs a finite decomposition. [PowerLimit](../TensorFrontier/PowerLimit.lean) splits a tuple of length $s+t$ into its two blocks, combines two decompositions and proves $R_{s+t}\le R_sR_t$. For a nonzero tensor this gives

$$
\lim_{s\to\infty}R_s^{1/s}=d^{\operatorname{exponent}(T,d)}.
$$

This connects the formal infimum to the usual per-copy definition. [GraphLimits](../TensorFrontier/GraphLimits.lean) uses a squeeze argument for the relaxed cubic graph costs. It permits different reweightings at different powers.

### Odd-cycle complements (B4)

A graph tensor has one label per edge. Each endpoint sees its own copy of the label, and the coefficient is one precisely when all shared copies agree. A binary edge can be viewed as a wire. A normalized spectral evaluation assigns a distance to each such wire. [WireScore](../TensorFrontier/WireScore.lean) relates the maximum total wire length to rank, including the conversion between coefficient arrays and the spectral library's tensor classes.

For a cyclic list of $2m+1$ points, let $S$ be the perimeter, $D$ the sum of distances over unordered pairs and $R_i$ the sum of distances from $i$. The central selection bound is

$$
D+(m-1)\min_i R_i\le m^2 S.
$$

Here is how the proof is organized.

1. [Comparison](../TensorFrontier/Comparison.lean) derives Ptolemy's inequality from squared-distance comparison. [Pivot](../TensorFrontier/Pivot.lean) and [Cycle](../TensorFrontier/Cycle.lean) give cyclic estimates by measuring deficits on chains.
2. If the diameter is large compared with the perimeter, [Thin](../TensorFrontier/Thin.lean) gives a selection by projection, a comparison chart and a discrete crossing. This avoids choosing a planar majorization of the polygon. [Crossing](../TensorFrontier/Crossing.lean) works without monotonicity of either chain.
3. For the remaining regime, [Fat](../TensorFrontier/Fat.lean) sums five-point estimates. There is an explicit analytic argument at $m=7$. [Selection](../TensorFrontier/Selection.lean) handles $m\ge 8$.
4. Orders 5, 7, 9, 11 and 13 use the data in the respective `Order` modules. [Certificate](../TensorFrontier/Certificate.lean) proves the validity of each primitive inequality and combination. [Digits](../TensorFrontier/Digits.lean) checks an integer polynomial identity by evaluation at a base larger than the sum of absolute coefficients. Induction on the lowest power proves that a zero evaluation forces the identity. This step uses kernel reduction. No optimizer, floating-point residual, or external coefficient file is trusted by the checker. The earlier draft used a separate finite test at order 15.
5. [AllPolygon](../TensorFrontier/AllPolygon.lean) assembles the cases. [Content](../TensorFrontier/Content.lean) uses a suitable mass on the selected point and the remaining list to bound $D-S$, exactly the sum of distances along the edges of the complement.

For actual spectral points, [PriceSpace](../TensorFrontier/PriceSpace.lean) realizes their distances in a CAT(0) space. [ActualMass](../TensorFrontier/ActualMass.lean) proves the constraint

$$
2\sum_{i,j} w_iw_jd_{ij} \le \left(\sum_iw_i\right)^2
\qquad (w_i\ge 0)
$$

by grouping complete graphs with repeated sites and taking real limits. This gives the upper bound. [Grouping](../TensorFrontier/Grouping.lean) finds a rectangular matrix product by grouping the vertices into sizes $m,1,m$. [RankTransfer](../TensorFrontier/RankTransfer.lean) converts its finite cost bound to the exponent. [OddRank](../TensorFrontier/OddRank.lean) matches the two estimates. The equality for the geometric supremum follows by sandwiching it between the rank exponent and the metric upper bound.

[Planar](../TensorFrontier/Planar.lean) recovers the planar MAX problem of Proposition 10.4 directly. It uses [InnerMetric](../TensorFrontier/InnerMetric.lean) to check CAT(0) comparison in real inner product spaces. If $k$ is the selected vertex, give it mass $1/(2m+3)$ and each other vertex mass $(m+1)/(m(2m+3))$. Those masses sum to one. [Tomar](../TensorFrontier/Tomar.lean) proves that the inequality already holds using this particular mass vector. The vector can be suboptimal. [ProbabilityMass](../TensorFrontier/ProbabilityMass.lean) also shows that the homogeneous supremum equals the maximum over the compact probability simplex.

The proof covers the exact unweighted conjecture at every odd order in its stated range. Extensions to neighborhoods of the weights and a classification of optimizers in the exploratory notes are separate questions.

### Expanders (C2)

The two questions in Tomar's expander paragraph test how much the CAT(0) hypothesis alone buys. Let $A$ be the adjacency operator, $r$ the degree and $\sigma$ a bound on all nontrivial adjacency eigenvalues. We exhibit connected graphs for which $\sigma/r$ tends to zero and the relaxation exceeds even the semidefinite optimum by more than $|E|/500$.

**Constructing the space.** Draw a link by joining each pair of distinct nonadjacent vertices by an interval of length $2\pi/3$. Cap angular distances at $\pi$. [AngularDistance](../TensorFrontier/AngularDistance.lean) minimizes over direct travel, travel through at most one complete edge and the cap. Any route crossing two complete edges has already reached the cap. [AngularRoutes](../TensorFrontier/AngularRoutes.lean) proves the triangle inequality. From an observer off an edge, the distances to its endpoints either differ by the edge length or sum to at least $2\pi$ minus that length.

[AngularCosine](../TensorFrontier/AngularCosine.lean) uses this last fact to put an upper cosine support at each point of each edge. [AngularJoint](../TensorFrontier/AngularJoint.lean) proves that at a junction at most one branch can lead toward the observer before the cap. The two one-sided supports give the sine interpolation inequality there. [SineJoin](../TensorFrontier/SineJoin.lean) joins the pieces. [ComparisonCone](../TensorFrontier/ComparisonCone.lean) turns this inequality into squared-distance comparison on the Euclidean cone. [ComparisonSpace](../TensorFrontier/ComparisonSpace.lean) recovers the metric triangle inequality, unit-speed segments and comparison on every subsegment. At radius one, edge distances in the original graph are 2 and all other distinct distances are $\sqrt3$.

**The lower bound.** For a probability vector $p$ write $s=Ap$. The neighborhoods of adjacent vertices are disjoint in a triangle-free graph, so $s_i+s_j\le1$ on edges. Weighting by $p_i p_j$ gives $2\sum_i p_i s_i^2\le\sum_i p_i s_i$. Expand the nonnegative average of $(s_i-1/2)^2$ to obtain $\sum_i p_i s_i\le1/2$. Thus twice the quadratic average of the distance table is at most $2+\sqrt3$. The ratio in [TriangleMass](../TensorFrontier/TriangleMass.lean) is at least $2|E|/(2+\sqrt3)$.

**The upper bound.** The graph on $\mathbb F_q^2$ has generators $(u,u^3)$ for $u\ne 0$, with $q=2^{2j+1}$. The draft uses character sums. The formal proof instead counts walks after adding a loop at every vertex. For prescribed first coordinate $a$, write the three steps as $a+u,a+v,a+u+v$. Their cubed coordinates sum to $a^3+uv(u+v)$. [CubicFibers](../TensorFrontier/CubicFibers.lean) shows that the last term takes value zero $3q-2$ times and any nonzero value $q-2$ times. Cubing is a permutation since $q\equiv 2\bmod 3$. Hence [ThreeSteps](../TensorFrontier/ThreeSteps.lean) gives

$$
B^3=2q B+(q-2)J,\qquad B=A+I,
$$

where $J$ is the all-ones operator. On zero-sum functions the $J$ term disappears. [WalkPolynomial](../TensorFrontier/WalkPolynomial.lean) bounds the quadratic form by expanding squares. It gives $\sigma=1+\sqrt{2q}$ for $r=q-1$. Summing over the coordinates of feasible vectors in [ExpanderSDP](../TensorFrontier/ExpanderSDP.lean) gives the upper bound $(1/2+\sigma/(2r))|E|$. For $j\ge4$ this is at most $8|E|/15$. [ExpanderAnswers](../TensorFrontier/ExpanderAnswers.lean) proves the strict gap, with arbitrary lower bound on the degree and arbitrary positive upper bound on $\sigma/r$.

### Worst-format odd-order rank (B1)

A normalized spectral evaluation realizing the exponent of a nonzero array yields a finite set of sites. Connecting them to a common center is a star. [OddUpper](../TensorFrontier/OddUpper.lean) bounds the exponent by the cost of any such star. Several constraints hold simultaneously on the sites, as recorded in [SpectralSites](../TensorFrontier/SpectralSites.lean) and proved in [ActualTests](../TensorFrontier/ActualTests.lean).

When no very long wire is present, [Variance](../TensorFrontier/Variance.lean) suffices. It moves toward one sample with a decreasing step size, averages over possible samples, then chooses a step at least as good as the average. This provides a finite squared-distance estimate without assuming existence of a barycenter.

For a longest segment of length $D$ close to one, let $e=1-D$. Project each site to the segment. [UnitZoom](../TensorFrontier/UnitZoom.lean), [SidePrice](../TensorFrontier/SidePrice.lean) and [FootTest](../TensorFrontier/FootTest.lean) get the required local price tests by rescaling at a projection point. The proof uses comparison, Pythagoras and the price of a flat triangle. It works at a singular point. In particular, it does not postulate a tangent space with an inner product. [Segment](../TensorFrontier/Segment.lean) bounds a site's transverse distance by

$$
\sqrt{5e/4}+e/2.
$$

[Median](../TensorFrontier/Median.lean) orders the projections. It chooses the median, moved inward by a controlled amount if it is too close to either endpoint. The $m$ projections on either side can be paired in the budget. The main terms in excess of $m$ are $-me+\sqrt{5e/4}$. Completing the square bounds these by $5/(16m)$. [OddGrowth](../TensorFrontier/OddGrowth.lean) controls all error terms with a threshold independent of the field.

For the lower bound, [CostExtension](../TensorFrontier/CostExtension.lean) and [CheapStar](../TensorFrontier/CheapStar.lean) supply an extension with controlled star cost. [MedianLower](../TensorFrontier/MedianLower.lean) gives a lower bound valid in the extended space. [OddPlane](../TensorFrontier/OddPlane.lean) places $m$ sites at each base vertex and one at the apex of an isosceles triangle of height $t$ and base $1-t^2$. It has semiperimeter one. With $t=1/(2\sqrt{m^2-1/4})$ this recovers the known lower bound $m^2/\sqrt{m^2-1/4}$. Only the spectral plane is required here. [PlaneExistence](../TensorFrontier/PlaneExistence.lean) supplies its all-field proof.

## Arithmetic complexity

### Common model and tensor input

[Arithmetic](../TensorFrontier/Arithmetic.lean) uses three ordinary models. The circuit budget counts binary arithmetic operations with reuse. The branching-program and formula budgets use the upstream formal models. All are nonuniform, division-free, with field constants allowed. The input is a formal polynomial, including over finite fields.

A degree-component border bound means membership, over the algebraic closure, in the Zariski closure of the vectors of coefficients of that degree from programs of the given size. The approximants may have much larger degree. [Window](../TensorFrontier/Window.lean) also defines a simultaneous version for all coefficients through a degree cap. [Transfer](../TensorFrontier/Transfer.lean) uses explicit polynomial coordinate maps for sums of substitutions. [Components](../TensorFrontier/Components.lean) and [Single](../TensorFrontier/Single.lean) relate simultaneous approximation and independently approximating each component with a uniform bound. The equivalence is at the level of polynomial-size families.

The geometric input used by the arithmetic lower bounds is isolated in [FlatInput](../TensorFrontier/FlatInput.lean). The full proof constructs it over the algebraic closure. Homogenizing prices and a repeated copying argument imply a lower bound for the state sum of each fixed witness graph with **any nonzero assignment weights**. See [BroadcastPrice](../TensorFrontier/BroadcastPrice.lean), [CopyProof](../TensorFrontier/CopyProof.lean) and [StateLower](../TensorFrontier/StateLower.lean). A coefficient chosen separately for every assignment is allowed. One cannot simply pull such a coefficient outside the sum.

### Two routes to the clique separation (A1, A2)

**Membership.** The verifier in [CliqueTree](../TensorFrontier/CliqueTree.lean) checks a set of Boolean vertex choices. Each vertex contributes its variable if selected and one otherwise. Each pair contributes the edge variable if both endpoints are selected and one otherwise. All tests are small binary expressions. One large product combines them. [CliqueEval](../TensorFrontier/CliqueEval.lean) proves the polynomial identity after summing over the choices of weight $k$. [Verifiers](../TensorFrontier/Verifiers.lean) supplies the inclusion of the smaller class. These arguments are independent of tensor geometry.

**First lower bound.** Start with a fixed hard graph whose local tables are of bounded arity. Display each possible local table entry as one potential clique vertex. Send the vertex variable to that entry, send the edge variable to zero for incompatible choices, and send it to one for compatible ones. A surviving clique has one entry per table. Compatibility glues these entries into one global edge labeling. [CliqueProjection](../TensorFrontier/CliqueProjection.lean) proves the equality by this bijection. [CliqueLower](../TensorFrontier/CliqueLower.lean) gives an arbitrarily large exponent at some fixed $k$ in all three models. [Separation](../TensorFrontier/Separation.lean) absorbs the fixed factor depending on $k$. This argument does not need the numerical clique bound below.

**Quantitative lower bound.** The second proof starts from a colored polynomial

$$
P(X)=\sum_{x\in[q]^k} w_x \prod_{I\in\binom{[k]}r} X_{I,x|_I}.
$$

Each table has its own set of variables. A support of cardinality at least $q^h$ and $b<h/\sqrt{8\lceil k/r\rceil}$ force cost greater than $q^b$ for sufficiently large $q$ and nonnegative $b$. The threshold is uniform in the support and its nonzero weights. The proof has four main steps.

1. [Buckets](../TensorFrontier/Buckets.lean), [Fibers](../TensorFrontier/Fibers.lean) and [Boxes](../TensorFrontier/Boxes.lean) map the support onto a product of separate alphabet sizes. At each coordinate, group fibers of comparable size. A finite counting argument gives one map hitting every requested letter in every retained fiber. The loss is at most $3k$ units in the chosen logarithmic scale. Increasing the fixed number of units absorbs this loss before taking the large-alphabet limit.
2. [Stopping](../TensorFrontier/Stopping.lean) keeps the two factors at a selected multiplication gate and the rest of the computation. [TripleRank](../TensorFrontier/TripleRank.lean) transfers the resulting three-part decomposition through the algebraic closure of the model. The proof works with coefficient tables indexed by slots, without assuming the input circuit is multilinear.
3. [InputBudget](../TensorFrontier/InputBudget.lean) handles a concentrated block by counting variables, also on the border. In the other case [WirePlacement](../TensorFrontier/WirePlacement.lean) provides a separate perpendicular coordinate for each wire, including repeated pairs. [SignedLoads](../TensorFrontier/SignedLoads.lean) uses mass $2p-1/D$ for a block of relative population $p$ among $D$ blocks. A mass can be negative. The variance identity still holds and $2p-1/D\le Dp^2$. [ForceTriangle](../TensorFrontier/ForceTriangle.lean), [TriplePrice](../TensorFrontier/TriplePrice.lean) and [BundlePrice](../TensorFrontier/BundlePrice.lean) turn these inequalities into a common price bound for the three parts.
4. [WireTags](../TensorFrontier/WireTags.lean) preserves full support after the projection. [Density](../TensorFrontier/Density.lean) chooses the scales in the correct order and [RobustClique](../TensorFrontier/RobustClique.lean) changes back to the original field. The theorem gives the fixed-parameter asymptotic statement. The more detailed finite estimates in the exploratory manuscript are outside this argument.

**From colored to uncolored.** [Rainbow](../TensorFrontier/Rainbow.lean) double-counts colorings to find one that keeps at least a $k^{-k}$ fraction of any collection of $k$-subsets. The loss is a constant in the host size. The surviving terms admit unique color-ordered tuples. Every other term contains a repeated color in an $r$-subset and vanishes under [the projection](../TensorFrontier/RainbowProjection.lean). A second projection sets vertex variables to one. [ColorCost](../TensorFrontier/ColorCost.lean) takes particular care to use the *linear* circuit cost of homogeneous extraction at fixed degree. A quadratic size overhead here would weaken the exponent. [OrdinaryClique](../TensorFrontier/OrdinaryClique.lean) absorbs constants including the difference between $n^k$ and $\binom nk$. For even $k$ and full support the exponent is $\sqrt{k}/2$. [ExplicitClique](../TensorFrontier/ExplicitClique.lean) takes $k=4(b+1)^2$, leaving room for an arbitrary fixed factor times $n^b$.

### Classification of homomorphism polynomials (A2, A8)

A pattern has two sorts of vertices and a finite set of edge occurrences. Each edge has one endpoint on each side. [Pattern](../TensorFrontier/Pattern.lean) requires the two endpoint maps to be surjective, which removes isolated vertices. Assign each left vertex a row and each right vertex a column. Multiply the indicated matrix entries with multiplicity and sum over all functions on the two sides. The functions can repeat values. [Signed](../TensorFrontier/Signed.lean) describes linear combinations with coefficients in a characteristic-zero field. Each nonzero two-sorted isomorphism class occurs at most once.

[Width](../TensorFrontier/Width.lean) defines the three width tests. The circuit test uses a tree decomposition with bags of size at most $k+1$. The branching-program test additionally orders every pair of bags by ancestry. The formula test uses the recursive definition of treedepth, taking disjoint unions for free and charging one for deletion of a vertex. Parallel edges matter for the polynomial but do not multiply the vertex budget.

| Model | Width | Fixed obstruction for the proof |
| --- | --- | --- |
| Circuit | Treewidth | Grid with degree-four junctions split |
| Algebraic branching program | Pathwidth | Complete binary tree |
| Formula | Treedepth | Path |

**Upper bounds.** The computation stores an assignment on the current boundary and sums over eliminated vertices. [OrderPlan](../TensorFrontier/OrderPlan.lean) and [Dynamic](../TensorFrontier/Dynamic.lean) turn decompositions into arithmetic constructions. A path permits a single continuing computation. A bounded-depth elimination permits duplicating work under a formula budget. [Build](../TensorFrontier/Build.lean) and [Simulate](../TensorFrontier/Simulate.lean) turn the constructions into the designated program models.

**Finding a usable witness.** [Menger](../TensorFrontier/Menger.lean), [Forest](../TensorFrontier/Forest.lean), [ExcludedGrid](../TensorFrontier/ExcludedGrid.lean) and [Depth](../TensorFrontier/Depth.lean) prove the required graph statements. The grid proof builds connected regions joined by many disjoint paths and extracts a crossing system. The forest proof is quantitative, though only existence of a threshold is needed. A minor alone could use too many matrix positions. Pack disjoint copies, pass to paths between the junctions, and choose an inexpensive copy. For each fixed witness and constant $A>0$, [Exclusion](../TensorFrontier/Exclusion.lean) gives a width threshold above which there is an eligible occurrence using at most $B$ active edges with $AB\le\min(|L|,|R|)$.

**Preserving the two ends of a wire.** [Roles](../TensorFrontier/Roles.lean) assigns ordinary vertices, hubs and wire interiors. An active edge may preserve the string on its wire or flip one bit. A sign sum rules out the wrong parities. Each port is used once. Internal labels occur an even number of times, so the sum of the changes in the bit group is precisely the change between the two endpoints. [Parity](../TensorFrontier/Parity.lean) proves the identity for any additive label system of exponent two. Extra even components, repeated edges and branches are allowed.

**Preventing cancellation.** Signs enforce parity but cannot by themselves prevent two different patterns from canceling. The proof gives formal tags to disambiguate contributions. When there is room, an injective tag monomial of a maximal eligible pattern identifies its two-sorted isomorphism type. Nonzero multiplicities survive in characteristic zero. See [DistinctRegime](../TensorFrontier/DistinctRegime.lean). When one side nearly fills the matrix, the volume bound forces the competing patterns into a small-side regime. [Sparse](../TensorFrontier/Sparse.lean) separates sparse moment expressions. [SmallSide](../TensorFrontier/SmallSide.lean) and [NarrowRegime](../TensorFrontier/NarrowRegime.lean) turn this into a smaller matrix of auxiliary tags.

A surviving history for one assignment yields such a history for every assignment by simultaneous translation of the bits along each wire. The tags are permuted, and one common scalar specialization avoids all the finitely many zero loci. [MarkerCode](../TensorFrontier/MarkerCode.lean) and [Extract](../TensorFrontier/Extract.lean) isolate the desired terms by interpolation. The outcome is a weighted state sum of full support using at most $(2T+1)(d+1)^4$ quadratic substitutions, with $T$ fixed by the witness and $d$ the degree cap. [Necessity](../TensorFrontier/Necessity.lean) compares the cost of this extraction with the hard state sum. The proof fixes a witness **after** bounding the polynomial cost of the proposed programs.

**Where the size assumptions enter.** [Fit](../TensorFrontier/Fit.lean) proves the room alternatives. For polynomial-length lists, total volume at most $n$ per term suffices. For necessity alone, the same volume permits up to $\exp(n^{1/2-\delta})$ terms for fixed $0<\delta<1/2$, eventually. Fractional slack on both sides allows unrestricted list length for necessity. The full upper bounds still require polynomial list length. For one pattern [PositiveWidth](../TensorFrontier/PositiveWidth.lean) bypasses the competition among terms, so a polynomial edge bound suffices without a volume bound.

**Symmetry needs a separate argument.** A bounded-width expansion gives a symmetric computation. Reversing this implication for a *particular* signed expansion is delicate because a different expansion can have much larger volume. [Shadow](../TensorFrontier/Shadow.lean) applies the parity identity to cuts. A crossing in the projected witness forces a boundary vertex associated with one of its endpoints. [Obstruction](../TensorFrontier/Obstruction.lean) and [Representations](../TensorFrontier/Representations.lean) then rule out **every** competing bounded-width representation, including ones of unrestricted length and volume. This closes the reverse implication that a citation to a representation theorem alone would leave open.

[OrbitCircuits](../TensorFrontier/OrbitCircuits.lean) represents unbounded sums and products with multisets. Independent permutations of rows and columns must extend to permutations of gates. The proof bounds the support of gate data, averages over permutations fixing a small set of names, and rewrites products using power sums in characteristic zero. This yields graph expressions of bounded width. Equivariant dynamic programming goes in the other direction. [Rigid](../TensorFrontier/Rigid.lean) and [RigidSymmetry](../TensorFrontier/RigidSymmetry.lean) add gates with value zero encoding individual addresses. Their incidence and inputs determine the only possible lift of each permutation. These additions respect the kind of circuit and the orbit bound. The symmetric part does not use spectral geometry. Comparing it with *ordinary* circuit complexity uses the ordinary lower bound.

**Checking the complete statement.** In [ArithmeticResults](../TensorFrontier/ArithmeticResults.lean), `Results.recognition` gives five equivalent tests against the same width bound. They are ordinary polynomial size, simultaneous border size, separate degree-component border size, polynomial orbit size, and polynomial orbit size with unique lifts. Its three alternative conditions each apply to the family as a whole. [Recognition](../TensorFrontier/Recognition.lean) includes the coefficient criterion. If an additive functional sends all weights at a given host order to positive reals, any nontrivial combination with nonnegative integer multipliers has positive image. For example, positivity of the real parts suffices over the complex numbers. Under this hypothesis the proof needs neither a total volume bound nor fractional slack.

### Subgraph polynomials (A3)

The injective analogue has a distinct obstruction. In [LogicalCover](../TensorFrontier/LogicalCover.lean), use all $m$ columns and the first $\lfloor n/2\rfloor$ rows, keeping the other rows as isolated vertices. A row contributes the product of its entries if selected. [Counting](../TensorFrontier/Counting.lean) constructs a two-variable sentence for each row histogram and multiplicity. Equivalence gives a permutation of rows, with a separate permutation of the entries within each row. That suffices for preservation of the normalized polynomial. On a $2r\times 2r$ host both the pattern and its complement require at least $r$ vertices in a cover. Hence the counting-width condition of the conjecture holds with constant two and its cover condition fails.

For $m>0$, write $R_i=\prod_j X_{ij}$. The same family gives a direct way to test the other two implications. [SubgraphRows](../TensorFrontier/SubgraphRows.lean) proves that every admissible subset of rows occurs exactly as many times as there are automorphisms, by translating each fiber using a permutation. [RowExpansion](../TensorFrontier/RowExpansion.lean) and [RowInterpolation](../TensorFrontier/RowInterpolation.lean) give the identity

$$
\operatorname{sub}_{F,n,m} =
 \sum_{|A|=\lfloor n/2\rfloor}\prod_{i\in A} R_i =
 [u^{\lfloor n/2\rfloor}]\prod_i (1+u R_i) =
 \sum_{t\in S} c_t\prod_i (1+t R_i)
$$

with $n+1$ distinct rational evaluation points. When $m=0$ the normalized polynomial is the constant one. The formula that counts subsets of rows would overcount in this case.

[RowGates](../TensorFrontier/RowGates.lean) constructs one gate per row product and reuses it at every sample. A row permutation moves its row index. Permuting the columns just permutes the wires entering each product. Each gate is determined by its operation and its incoming edges. Induction on the level therefore gives a unique extension of every symmetry. [RowCost](../TensorFrontier/RowCost.lean) counts $nm+5n^2+8n+3$ wires when both dimensions are positive. Counting each used input once gives total size at most $2nm+9n^2+16n+7$. The [combined statement](../TensorFrontier/RowCounterexample.lean) also handles empty matrices and includes a separate cubic bound for ordinary formulas, which have to repeat the row products.

#### When both sides have room

The half-row counterexample fills one side. In a different regime the size of a matching gives the right criterion. Let $G$ be the pattern, with $\ell$ left vertices and $r$ right vertices, and let $g=\min(n-\ell,m-r)$. The polynomial in [CloneHost](../TensorFrontier/CloneHost.lean) sums the product of edge entries over independent injections of the two parts. We allow multiplication by any nonzero scalar. [SubgraphFamily](../TensorFrontier/SubgraphFamily.lean) makes the quantifiers uniform over the index set, including families with many different patterns on the same size of host.

| Test on simple patterns without isolated vertices | Hypothesis | Result |
| --- | --- | --- |
| Bounded counting width on rational matrices | $g\to\infty$ with $n+m$ | [Equivalent to bounded matching number](../TensorFrontier/SubgraphLogic.lean) |
| Polynomial gate orbits under independent permutations, also for rigid symmetry | Square hosts, $g\to\infty$, characteristic zero | [Equivalent to bounded matching number](../TensorFrontier/SubgraphOrbits.lean), including patterns with repeated edges |
| Polynomial total size without symmetry, including degree-component border size | $n+m\le g^p$ eventually for fixed $p$, characteristic zero | [Equivalent to bounded matching number](../TensorFrontier/SubgraphClassification.lean) |

Both arithmetic rows of this table apply separately to circuits, algebraic branching programs and formulas. The square-host orbit proof does not itself bound total size. A separate construction below also gives polynomial total size for rigid symmetric circuits on simple patterns. The proofs of the two lower bounds share a selection identity. They then use different test tables. The proof here goes directly to weighted cliques and a parity obstruction, bypassing the intermediate reduction to arbitrary fixed hard patterns in the draft.

**A selection identity.** Fix a matching of $s=k^2$ edges. There is no induced-matching requirement. Give a vertex either the inactive label or a pair $(i,a)$ where $i$ is one of $k$ colors and $a$ is one of $q$ letters.

1. On each side make $u$ copies of the inactive position and $v$ copies of each active label. The two sides can use different parameters. [CloneFibers](../TensorFrontier/CloneFibers.lean) counts the injections with a given assignment to labels. A label used $b$ times contributes the falling factorial $(v)_b$, and the inactive label contributes $(u)_{b_0}$. Set entries meeting extra positions to zero. Since there are no isolated vertices, this is an exact padding operation.
2. [FallingSamples](../TensorFrontier/FallingSamples.lean), [CloneSamples](../TensorFrontier/CloneSamples.lean) and [CloneReduction](../TensorFrontier/CloneReduction.lean) construct a linear combination picking out precisely $s$ active vertices per side, by selecting the coefficient of $(u)_{\ell-s}$ or $(u)_{r-s}$ in the falling-factorial basis. Then take the ordinary coefficient of $v^k$ on each side. We need $v=0,\ldots,s$ and at most $k^3q$ extra positions per side.
3. For a pair of active labels use $1+tT_{(i,a),(j,b)}$, except for disabled ordered color pairs. Use one for all other entries inside the construction. Alternate over subsets of disabled pairs and take the coefficient of $t^{k^2}$. [ColorFilter](../TensorFrontier/ColorFilter.lean) and [MatchingProjection](../TensorFrontier/MatchingProjection.lean) show that exactly one occurrence of every ordered color pair is selected.
4. All colors now occur. The product of falling factorials vanishes to order at least the number of distinct active labels. To contribute to $v^k$ there must be precisely one letter for each color. On each side the coefficient is $(-1)^{s-k}\prod_{b>0}(b-1)!$, with the product over occupied labels of respective multiplicities $b$. The two signs cancel.

Consequently [MatchingLabels](../TensorFrontier/MatchingLabels.lean) and [MatchingWeight](../TensorFrontier/MatchingWeight.lean) give a sum of the form

$$
\sum_{a,b\in[q]^k} M_{a,b}\prod_{i,j=1}^k T_{(i,a_i),(j,b_j)}.
$$

Every $M_{a,b}$ is a **positive integer**. To see positivity, index the $k^2$ disjoint edges by ordered color pairs. Put the prescribed letters on their endpoints and choose just these edges in the product expansion. Other witnesses cannot cancel this contribution. [MatchingWitness](../TensorFrontier/MatchingWitness.lean) formalizes the argument.

**Arithmetic lower bound.** [MatchingClique](../TensorFrontier/MatchingClique.lean) tests equality of the two letters on the diagonal, supplies a separate clique variable above the diagonal and uses one below. This gives the complete support of a weighted colored clique polynomial. The weights need not be equal. [MatchingCost](../TensorFrontier/MatchingCost.lean) proves a size estimate for the substitution and linear combination in the border model. For large $q$ the polynomial overhead has exponent independent of $k$. [MatchingLower](../TensorFrontier/MatchingLower.lean) chooses $k$ after bounding this overhead and uses a power of two $q$ with $k^3q\le g$ and $g\le q^3$. The robust clique theorem rules out any prescribed bound $a(n+m)^b$ once $g$ and the matching are sufficiently large. For simple patterns the degree is at most $nm$. A separate degree bound permits parallel occurrences in the finite lower bound. [ArithmeticResults](../TensorFrontier/ArithmeticResults.lean) discharges the geometric input.

**Counting lower bound.** Work over rational inputs. A letter is a row of $k$ bits. On diagonal color pairs require identical letters with a specified parity off the diagonal. On different colors $i,j$ require that bit $j$ of the letter at $i$ agrees with bit $i$ of the letter at $j$. Compare all-even parity with a single odd requirement. The all-zero assignment works in the first case. The second case would yield a symmetric matrix of bits with odd off-diagonal sum. This is impossible. The positive integers in the identity above therefore separate the answers. See [ParityObstruction](../TensorFrontier/ParityObstruction.lean).

Why can a bounded number of logical variables fail to see this? [ParityRows](../TensorFrontier/ParityRows.lean) and [ParityGame](../TensorFrontier/ParityGame.lean) give a bijection for each next move. Translate the letters of each color by a bit row of the required parity. Keep translations already visible, enforce reciprocal bits with the visible rows, and adjust any remaining parity in a different hidden column. With at least two colors still hidden this can be done before the new entry is chosen. [CountingMoves](../TensorFrontier/CountingMoves.lean) proves invariance by induction on formulas. [ParityCopies](../TensorFrontier/ParityCopies.lean) and [ParityBoards](../TensorFrontier/ParityBoards.lean) carry the moves through copies, padding, disabled pairs and the sample substitutions. Hence every pair of sample boards is indistinguishable, whereas their linear combinations have different answers. [MatchingWidth](../TensorFrontier/MatchingWidth.lean) obtains the finite obstruction

$$
d+1<k,\qquad \nu(G)\ge k^2,\qquad g\ge k^3 2^k
\quad\Longrightarrow\quad \text{counting width}>d,
$$

where $\nu(G)$ is the maximum matching size. The counting argument needs neither a complexity assumption nor a spectral point.

**Upper bounds.** The endpoints of a maximal matching form a cover. [MatchingCover](../TensorFrontier/MatchingCover.lean) bounds both parts of that cover. [CoverSum](../TensorFrontier/CoverSum.lean) branches over its two injections. In each branch the remaining vertices are classified by their neighborhoods in the cover, and the two remaining sides can be assigned independently. [TypeInjection](../TensorFrontier/TypeInjection.lean) and [TypeFormula](../TensorFrontier/TypeFormula.lean) extract the prescribed multiplicity of each type by interpolation, including the option to leave a host position unused. For bounded cover size, the number of types is bounded. [CoverFormula](../TensorFrontier/CoverFormula.lean) gives an explicit polynomial formula bound. For counting, [ProfileInjections](../TensorFrontier/ProfileInjections.lean) pairs the choices of injections using their finite logical profiles. [CoverLogic](../TensorFrontier/CoverLogic.lean) uses one fresh variable beyond the cover to recover the branch sums.

**Square hosts and symmetry.** [QuotientSum](../TensorFrontier/QuotientSum.lean) expands the injection constraints by inclusion-exclusion over forbidden collisions. The cover maps to a cover in each quotient. [CoverPlans](../TensorFrontier/CoverPlans.lean) bounds the three widths, giving a bounded-width presentation. Conversely [CountingPlan](../TensorFrontier/CountingPlan.lean) proves by induction along an evaluation plan that a width-$w$ presentation is invariant under counting equivalence with $w+1$ variables. [InjectivePresentation](../TensorFrontier/InjectivePresentation.lean) transfers this to the unscaled rational evaluation, which is subject to the parity obstruction. Applying the checked symmetry characterization proves [the square-host theorem](../TensorFrontier/SubgraphOrbits.lean). This argument allows arbitrarily many terms and arbitrarily high degrees in the presentation.

#### Rectangular hosts and full-size Boolean patterns

Padding a simple pattern with enough isolated vertices gives a Boolean matrix $M$ of size $n\times m$. Define

$$
B_M(X)=\sum_{\pi\in S_n,\ \rho\in S_m}
\prod_{(i,j):\,M_{ij}=1} X_{\pi(i),\rho(j)} .
$$

Every permutation is counted. Thus a given monomial can occur repeatedly. [RectNormalize](../TensorFrontier/RectNormalize.lean) proves the relation with a smaller pattern embedded into the matrix. Every injection extends to the same positive number of permutations on its side. Divide by the two multiplicities to recover the unscaled injection polynomial in characteristic zero. Isolated rows and columns remain meaningful in the Boolean-matrix convention.

Call the minimum number of rows and columns one must delete in total to leave a matrix depending only on its row or only on its column the **deletion number**. Constant and empty remainders are allowed. The half-row example has deletion number zero. [MatrixDeletion](../TensorFrontier/MatrixDeletion.lean) proves that at the surviving entries the equivalent test is

$$
M_{bd}-M_{bc}-M_{ad}+M_{ac}=0
$$

for every choice of two rows $a,b$ and columns $c,d$. For a Boolean matrix, any nonzero difference between two columns in one row then fixes their two values in every row. This forces every other column to be constant too. If no such difference exists the matrix already depends only on the row.

Here are the results for any family of nonzero scalar multiples of $B_M$. A type is an entire distinct row or column, independently of how often it occurs.

| Test | Hypotheses and conclusion |
| --- | --- |
| [Counting width](../TensorFrontier/DeletionLogic.lean) | With at most $D$ distinct rows for fixed $D$, bounded width on rational inputs is equivalent to bounded deletion number. There is no condition on aspect ratio. |
| [Symmetric circuits](../TensorFrontier/RectClassification.lean) | With the same bound on row types and comparable dimensions, the same criterion characterizes both polynomial gate orbits and polynomial total size of rigid symmetric circuits in characteristic zero. |
| [Arithmetic upper bounds](../TensorFrontier/DeletionArithmetic.lean) | Bounded deletion number gives polynomial-size formulas, branching programs and circuits over any infinite field. |
| [Arithmetic lower bounds](../TensorFrontier/ArithmeticResults.lean) | With boundedly many row types in characteristic zero, if deletion number grows at least as a fixed positive power of $n+m$ along a subsequence, even polynomial-size border circuits are impossible. This rules out the three ordinary models and their degree-component border versions. |

The upper bounds, including counting and rigid symmetric circuit size, need neither a type hypothesis nor comparability. The lower bounds for unrestricted arithmetic do not decide the intermediate regime of unbounded deletion number growing more slowly than every positive power.

**Upper bounds by fixing images.** Let $U,V$ be a deletion set of total size at most $t$. Suppose the remainder depends on the row. In each branch fix the distinct images of $U$ and $V$. A remaining row is specified by its neighborhood in $V$ and a bit telling whether it uses every remaining column. A remaining column is specified by its neighborhood in $U$. Every unassigned column must be used. Therefore the product over all its entries in a full remaining row is independent of how those columns are ordered. [DeletionBlocks](../TensorFrontier/DeletionBlocks.lean) and [DeletionSum](../TensorFrontier/DeletionSum.lean) factor the branch into the product on the fixed rectangle and two independent type-assignment sums. Transpose for a column-dependent remainder.

There are at most $(n+m+1)^t$ choices for the fixed images. Interpolation in a bounded number of types yields a polynomial formula for each choice. For counting width, [DeletionProfiles](../TensorFrontier/DeletionProfiles.lean) and [DeletionLogic](../TensorFrontier/DeletionLogic.lean) use at most $t+2$ names to match the branch values, including the full-row product. For symmetry, [RectPlacement](../TensorFrontier/RectPlacement.lean) uses one grid of interpolation values and coefficients for all choices. [RectAssembly](../TensorFrontier/RectAssembly.lean) assembles a permutation-invariant expression. [RectCompilation](../TensorFrontier/RectCompilation.lean) shares identical expressions, proves the extension is unique and bounds the number of gates **and wires**. This proof works even when the number of fixed positions is large, provided the number of possible assignments and the number of types meet [the specified bounds](../TensorFrontier/RectFeasible.lean).

**Why many deletions force hardness.** A bound $D$ on row types gives a bound $2^D$ on column types. Put $B=\max(D,2^D)$ and let $k,q$ be the numbers of colors and letters. Write $L=k(q+1)+1$. If the deletion number exceeds $2B^2L$, [ReservedSlots](../TensorFrontier/ReservedSlots.lean) finds a configuration with the following properties.

1. On each side divide types into rare and abundant ones. Among $B+1$ consecutive multiplicity intervals of length $L$ starting at zero, some interval is empty. Below that interval there are at most $B^2L$ positions. Every type above it has enough copies to reserve positions and still meet the chosen cutoff outside. See [TypeGap](../TensorFrontier/TypeGap.lean).
2. Deleting rare positions leaves a nonzero mixed difference. Holding the two chosen columns fixed, choose a pair of abundant rows at minimum Hamming distance subject to keeping a nonzero difference. A third abundant row agreeing wherever those two agree must be one of them. Otherwise one of the two shorter comparisons would retain a nonzero difference. Repeat on columns with the chosen rows fixed. [MixedPair](../TensorFrontier/MixedPair.lean) proves this isolation property. Call the selected types on each side the base and the alternative. Denote the nonzero mixed difference by $\Delta$.
3. On each side reserve $q$ active positions and one base reference position per color. Initially just one active position of each color has the alternative type. Reference positions are exterior to the active set. Every type still has an exterior representative.

An arbitrary permutation in $B_M$ may disturb this arrangement. Four extracted counts control what survives. Freeze the exterior rectangle. Also freeze active-to-exterior and exterior-to-active entries where the two selected types agree. Count the ones in the two masks of frozen ones and frozen zeros. Requiring the original counts forces every frozen entry. The exterior agrees with the original and displays every type. [DecodeTypes](../TensorFrontier/DecodeTypes.lean) shows that after aligning exterior types, only abundant types can occur in active positions. The isolation argument leaves just the two selected types. Thus one exterior probe distinguishes them. Two further counts, one per side, require exactly $k$ alternatives among the active positions. [PinExterior](../TensorFrontier/PinExterior.lean), [MarkedSlots](../TensorFrontier/MarkedSlots.lean) and [ExteriorMasks](../TensorFrontier/ExteriorMasks.lean) prove these facts. Each mask count is obtained by multiplying the entries in the mask by a scalar and interpolating the result in that scalar. This uses the given dimensions throughout.

For a letter pair in a pair of colors, put its test entry into a four-corner difference using the two corresponding reference positions. More explicitly its signs are $+,-,-,+$ on the active pair, the two mixed pairs and the reference pair. This is a linear perturbation of an all-ones input. Disable sets of ordered color pairs as in the earlier selection identity, and select the term of degree $k^2$ in the perturbation. The sum over corners reads precisely the mixed difference of the permuted pattern. It is zero unless both active positions have the alternative type, in which case it is $\Delta$. Every color now needs an alternative, and there are only $k$ per side. Hence there is exactly one per color. See [ActiveContrast](../TensorFrontier/ActiveContrast.lean) and [BalancedEntries](../TensorFrontier/BalancedEntries.lean).

The surviving expression in [ContrastFilter](../TensorFrontier/ContrastFilter.lean) has the form

$$
\Delta^{k^2}\sum_{a,b\in[q]^k} c_{a,b}\prod_{i,j=1}^k T_{(i,a_i),(j,b_j)}.
$$

All $c_{a,b}$ are positive integers. Independently permuting the initial alternative within each color realizes every word pair, as proved in [MixedWords](../TensorFrontier/MixedWords.lean). The common factor prevents cancellation even when $\Delta<0$.

With $k=d+2$ and $q=2^k$ the parity test gives incompatible answers. [MaskGame](../TensorFrontier/MaskGame.lean) proves that the logical bijections preserve every sample, including the sums at the reference positions and the four masks. This proves [the finite deletion bound](../TensorFrontier/TypeObstruction.lean). In the arithmetic argument, [SaturatedClique](../TensorFrontier/SaturatedClique.lean) substitutes the weighted clique test instead. There are at most $2^{k^2}(nm+1)^5$ samples, including the four masks. [SaturatedLower](../TensorFrontier/SaturatedLower.lean) absorbs that overhead, selects $k$ and a power of two $q$, and applies the robust clique bound. The quantifiers in [DeletionArithmetic](../TensorFrontier/DeletionArithmetic.lean) allow arbitrary intervening instances.

**What dimensions change.** In the growing-slack regime a bounded matching gives a bounded deletion set after padding. The same construction and the counting obstruction therefore give [the rectangular matching criterion](../TensorFrontier/RectSubgraphs.lean) for simple patterns when both dimensions, if large, are polynomially comparable. If comparability fails, [RectSchedule](../TensorFrontier/RectSchedule.lean) gives a different example from the half-row family. Take a square block of ones of the largest side $t$ with $2t\le s$ and $s^t\le n+m+1$, where $s=\min(n,m)$. The deletion number is $t$, but one can afford all choices of active images on the smaller side. The resulting polynomial has rigid symmetric circuits of polynomial size and unbounded counting width. The [separate note](RECTANGLES.md) gives the exact condition for all polynomial families, the proof with separate orbit bounds, and a simpler counterexample using one homomorphism sum and only binary inputs.

<a id="cubic-objectives"></a>

### A cubic graph with seven equal objectives (C1)

[Inflation](../TensorFrontier/Inflation.lean) replaces every input vertex by a bipartite graph on 21 vertices with 30 internal edges and three terminals. [TriangleFree](../TensorFrontier/TriangleFree.lean) checks simplicity and absence of triangles. Internal edges cross the two shores, and no vertex has two external edges.

A cut of the input extends to the output with all internal edges crossing. For the converse, [FourMass](../TensorFrontier/FourMass.lean) and [DiameterRound](../TensorFrontier/DiameterRound.lean) use the quadratic constraint and Ptolemy's inequality. [TerminalCost](../TensorFrontier/TerminalCost.lean) charges the rounding error of the external edges to the deficits inside each copy. [CubicEquality](../TensorFrontier/CubicEquality.lean) proves the formula $30|V|+\operatorname{MaxCut}(G)$ for the cut and the two distance optimizations.

For the rank lower bound the crossing assignments of a cut display a diagonal minor at every power. Its determinant stays nonzero under arbitrary reweighting on the prescribed support. [DiagonalMinor](../TensorFrontier/DiagonalMinor.lean) and [CrossingRank](../TensorFrontier/CrossingRank.lean) prove this works on the algebraic closure of the rank condition. The upper bound comes from the spectral realization of the unweighted tensor. The squeeze gives the same answer for ordinary, support, border and border-support rank exponents. Each leg of the binary graph tensor has dimension eight.

[CubicGap](../TensorFrontier/CubicGap.lean) formalizes the local port map, relative-error arithmetic and the decision threshold. [References](../REFERENCES.md) states exactly where the external complexity theorem enters.

<a id="fixed-girth"></a>

### Arbitrarily large fixed girth (C1)

The formal proof uses the second fixed-girth construction in the revised draft. Replace each internal edge by its own bipartite cubic graph with one edge removed. Connect its two free ports to opposite shores of the old edge. Leave the external matching unchanged. Every cut of the source extends through all the new edges, giving a lower bound $c_g n+M$, where $M$ is the original maximum cut. If the bipartite graph has $s_g$ vertices per shore, then $c_g=30(3s_g+1)$.

[WordBalls](../TensorFrontier/WordBalls.lean) and [RisingGraph](../TensorFrontier/RisingGraph.lean) construct the auxiliary graph on two copies of a finite permutation group. Following a word initially at the empty word gives a height. Below height $g$, at most one of three directions fails to increase height. Thus any nonempty vertex set in which every vertex has two neighbors within the set contains at least $g$ vertices. Even one vertex with only one neighbor is allowed if selected as the initial vertex. This handles a missing edge because only a present endpoint with an absent opposite endpoint can be exceptional. [PlugGirth](../TensorFrontier/PlugGirth.lean) converts the argument into the extended girth inequality for a Mathlib simple graph.

For the upper bound write $\delta(x,y)=1-d(x,y)$. [PlugCost](../TensorFrontier/PlugCost.lean) shows that one modified bipartite graph can carry the old estimates. Let $u$ and $v$ be the old endpoints and $E$ the sum of the deficits on the replacement. There is a first neighbor $w$ with $\delta(u,w)\le E$, and a last neighbor $z$ with

$$
d(u,z)+2\delta(z,v)\le 2E.
$$

For the second estimate, take two perfect matchings of the original bipartite graph. In one matching replace the missing origin endpoint by $u$. Sum the two-step inequalities over the other shore. All terms involving distance from $u$ cancel by the matching permutations except the one at the missing edge. These two estimates suffice for the entire averaging argument in [RouteBudget](../TensorFrontier/RouteBudget.lean). [PlugRanks](../TensorFrontier/PlugRanks.lean) and [PlugGap](../TensorFrontier/PlugGap.lean) then give the four rank conclusions and an explicit positive tolerance for each fixed $g$. The construction has a very large constant depending on $g$.

### From the gap to a computational problem

[WordMachine](../TensorFrontier/WordMachine.lean) includes a two-stack machine with a finite transition table. [PortSchemes](../TensorFrontier/PortSchemes.lean) implements each graph replacement by a fixed letter substitution. Composing a machine with that substitution only changes the symbols emitted by its transitions. The sequence of states, stack changes and running time are preserved. The target words have a fixed-size block per pair of source vertices.

[CutPromise](../TensorFrontier/CutPromise.lean) defines a separate disjoint decision promise for each objective. Every admissible approximation gives the right answer via a threshold comparison. [CubicHardness](../TensorFrontier/CubicHardness.lean) and [RandomReduction](../TensorFrontier/RandomReduction.lean) transfer the numerical source gap under the corresponding reduction convention. In the randomized case, each random tape that succeeds for the source also succeeds for the target. [FixedGap](../TensorFrontier/FixedGap.lean) proves a deterministic transfer using any constant ratio above one, with a tolerance that depends on that ratio. See [the external assumptions](../REFERENCES.md) before quoting a numerical hardness conclusion.

### The numerical result from parity (C1)

The main source for the numerical relative bound and additive hardness is [bounded Label Cover](PARITY.md#cover). The explicit hypothesis is [`Projection.EdgeList.Source`](../TensorFrontier/EdgeSource.lean). [EdgeAlphabet](../TensorFrontier/EdgeAlphabet.lean) changes the label sets. [EdgeBridge](../TensorFrontier/EdgeBridge.lean) numbers the incidences and constructs the table from a list of projections and binary vertex names. [EdgeAccuracy](../TensorFrontier/EdgeAccuracy.lean) gives the final conclusions from that list. [GameExpansion](../TensorFrontier/GameExpansion.lean) converts one unpadded edge table to any of the fixed block layouts. [WordReduction](../TensorFrontier/WordReduction.lean) verifies that the two-stack computation can be composed with a source reduction in polynomial time. [CoverAccuracy](../TensorFrontier/CoverAccuracy.lean) combines this with the following argument. [QueryBias](../TensorFrontier/QueryBias.lean) computes the parity bias by finite Fourier expansion. [QuerySound](../TensorFrontier/QuerySound.lean) and [ProjectionGame](../TensorFrontier/ProjectionGame.lean) turn it into a labeling bound. [ProjectionWord](../TensorFrontier/ProjectionWord.lean) gives the occurrence bound and an exact letterwise implementation of the parity tests. In particular [`Projection.parity`](../TensorFrontier/ProjectionGap.lean) proves the intermediate premise, which also follows externally from Håstad's construction.

[ParityHardness](../TensorFrontier/ParityHardness.lean) now gives the deterministic result for relative error $10^{-4}$. [ProjectionAccuracy](../TensorFrontier/ProjectionAccuracy.lean) covers the larger of the relative tolerance and [any prescribed sublinear additive error](PARITY.md#errors). [OccurrenceGap](../TensorFrontier/OccurrenceGap.lean) regularizes the instance. [Amplifier](../TensorFrontier/Amplifier.lean) proves existence of the variable graphs by counting cuts and permutations. [ParityGate](../TensorFrontier/ParityGate.lean) tests a four-bit equation with six-cycles and squares. The resulting loopless cubic multigraph has $144m$ vertices and cut value $210m+2K$ for $m$ regularized equations of which at most $K$ can hold simultaneously, with equality attainable for $K$. The exact size makes the numerical gap survive addition of the offset. The [detailed argument](PARITY.md) includes the source convention, local proof, counting estimates, two thresholds and the separate conditional six-checker version.

### The deterministic reduction from degrees one through three

The assumption of [SubcubicHardness](../TensorFrontier/SubcubicHardness.lean) has the thresholds of Chuzhoy and Khanna, Theorem 5.1. Suppose the input has $n>0$ vertices, $m$ edges, total degree $d=2m$ and maximum cut $M$. Store the unused ports as fixed points. Take two copies and match each unused port to its counterpart on the other layer. There are $3n-d$ new edges. Every cut restricts to two cuts on the original graph. An optimal cut and its complement cut every new edge. Thus the new optimum is exactly $2M+3n-d$. [DoubleCut](../TensorFrontier/DoubleCut.lean) proves the identity including the case of parallel edges.

Let $c$ denote the overhead per vertex in the triangle-free or high-girth construction. The doubled instance now has any of the seven values

$$
B=(2c+3)n-d+2M \le (2c+3)d,
$$

since every vertex has positive degree and $2M\le d$. If the source gap is between $s m$ and $t m$, choose fixed rational numbers $s<u<v<t$. With relative error at most $(v-u)/(4(2c+3))$, an estimate $a$ differs from $B$ by at most $(v-u)d/4$. Therefore the test

$$
  2\big(a-(2c+3)n+d\big)>(u+v)d
$$

rejects every low instance and accepts every high one. [SubcubicGap](../TensorFrontier/SubcubicGap.lean) verifies this calculation. The word carries $n$ and $d$ as unary counts. The two layers fit inside a fixed-size block, so [DoubleWord](../TensorFrontier/DoubleWord.lean) can perform the entire graph transformation by one substitution per letter. [PairedTarget](../TensorFrontier/PairedTarget.lean) verifies the transfer for every binary language admitting the source reduction. The graph problem in the conclusion is defined on arbitrary admissible graphs in this representation. The decision procedure receives no coloring, source graph or other objective value.

### Any fixed additive error (C1)

Two different normalizations appear in the approximation problem. Relative error bounds the error as a fraction of the true value. An additive guarantee bounds the error in the value itself. We can allow any fixed additive error in the growing-order problem.

The completed cubic graph has $2n$ vertices and a cut of size at least $2n$. With the notation above this gives $B\ge (2c+2)n$. For $c\ge 0$ the absolute error allowed by the relative-error test is therefore at least

$$
\frac{v-u}{4(2c+3)} B \ \ge\ \frac{v-u}{6}n.
$$

Given a fixed $\eta\ge 0$, choose an integer $r\ge 1$ so that $r(v-u)/6\ge\eta$. Take $r$ disjoint copies of the completed cubic graph **before** using the graph replacement. A cut on the disjoint union restricts to a cut of each copy and one can repeat an optimal cut. The optimum therefore multiplies by $r$. The graph replacement formula gives $rB$ for each target objective. This ordering of operations avoids any hypothesis on tensor-rank multiplicativity with a changing number of legs.

[CutCopies](../TensorFrontier/CutCopies.lean) proves that dividing an estimate by $r$ now tolerates absolute error $\eta n$ on the larger instance. Since $n\ge 1$, the [target promise](../TensorFrontier/AdditiveGap.lean) can use the fixed tolerance $\eta$. The number of copies is independent of the graph size. [CopyWords](../TensorFrontier/CopyWords.lean) verifies the output word one block at a time. [AbsoluteError](../TensorFrontier/AbsoluteError.lean) states the result for every field, objective and positive fixed girth bound, with a rational postprocessing comparison.

## Reading the verification claims

The [axiom reports](../Audit.lean) and [statement index](THEOREMS.md) serve different purposes. The reports check what axioms a declaration uses. The index shows what it says and which other declarations it invokes. Neither test certifies that a research question has the intended historical status. The literature comparison and translation of terminology are part of the review.
