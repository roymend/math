# When do small gate orbits characterize bounded treewidth?

**A correction for arbitrary rectangles, with a single-pattern example**

Let $n$ and $m$ be the numbers of rows and columns of a matrix of variables. If $m$ is much larger than $n$, a circuit of size polynomial in $n+m$ can afford to list every ordered $k$-tuple of rows, even for some $k$ tending to infinity. This elementary observation changes the answer to two questions. Can such a symmetric circuit always be expressed using bounded-treewidth homomorphism polynomials? Does a fixed number of variables in counting logic always suffice to preserve its value?

Here is the exact dimension condition for affirmative answers to both questions. The counterexample outside this regime consists of a single complete bipartite pattern at each size. A second characterization, using two orbit bounds, works at every aspect ratio.

## Statements

A **schedule** is a pair of functions $n,m:I\to\mathbb N$. Fix a field $F$ of characteristic zero. At index $i$ a polynomial $P_i$ is a formal polynomial over $F$ in the entries of an $n(i)\times m(i)$ matrix. Omit the index when discussing a single instance. Put $s=\min(n,m)$ and $N=n+m$. Say the schedule is **comparable** if

$$
\exists p,H\in\mathbb N\quad\forall i\in I,\qquad s\ge H\implies N\le s^p.
$$

For instance $m=n^{100}$ satisfies this condition. Taking all pairs $(n,m)$ does not. A schedule with one dimension bounded satisfies the condition vacuously. No growth or monotonicity of either dimension is required.

For a bipartite multigraph $G=(L,R,E)$ with specified sides define

$$
\operatorname{hom}_{G,n,m}(X)
=\sum_{f:L\to[n]}\sum_{g:R\to[m]}
  \prod_{uv\in E} X_{f(u),g(v)} .
$$

Each edge occurrence contributes a factor. The maps may identify vertices. A **bounded-width presentation** is a finite linear combination of such polynomials at every index, with one common bound on the treewidth of every contributing pattern. The coefficients, degrees, sizes and numbers of summands need no other bounds. Isolated vertices can be removed by multiplying the coefficient by $n$ or $m$ for each removed vertex. Lean uses patterns without isolates, including the empty pattern. See [Pattern](../TensorFrontier/Pattern.lean), [Width](../TensorFrontier/Width.lean) and [RectPresentations](../TensorFrontier/RectPresentations.lean).

A circuit uses constants, variables, sums and products. It has one output and one input gate for each used label. A multiset of children records the wires, with repetitions. Row and column permutations act independently. Each must extend to a circuit automorphism, fixing the output. **Rigid** means that every extension is unique. The **global** bound requires the number of possible images of any gate to be polynomial in $N$. The **separate** bounds use only row permutations and only column permutations, with bounds polynomial in $n$ and in $m$, respectively. All polynomial bounds are uniform. For a nonrigid circuit the lower bounds allow even a choice of one extension per group element. See [RectGates](../TensorFrontier/RectGates.lean), [RectWidth](../TensorFrontier/RectWidth.lean) and [RectSides](../TensorFrontier/RectSides.lean).

Counting width at most $d$ means that two matrices of the same dimensions agreeing on all $d$-variable counting sentences give the same value. The vertex domain consists of the disjoint row and column sorts. Each rational entry value has a predicate. We consider either all rational matrices or only zero-one matrices. In the second case the predicates reduce to adjacency and its complement on row-column pairs. The test is **invariance**, with no bound on formula length. See [Counting](../TensorFrontier/Counting.lean).

**Theorem A.** On every schedule, bounded-width presentation is equivalent to the separate bounds. This holds with or without rigidity. The construction from a presentation simultaneously gives a rigid circuit with the global bound. It places no polynomial bound on the total circuit size. [Lean statements](../TensorFrontier/RectRepair.lean)

**Theorem B.** The following statements about a fixed schedule are equivalent.

1. The schedule is comparable.
2. For every polynomial family, the global orbit bound is equivalent to bounded-width presentation.
3. For every polynomial family, the global orbit bound implies bounded counting width on rational matrices.
4. For every polynomial family, polynomial **total size** of rigid symmetric circuits implies bounded counting width on zero-one matrices.

One can require rigidity in items 2 and 3. One can replace rational matrices by zero-one matrices in item 3. See [RectRepair](../TensorFrontier/RectRepair.lean), [RectSchedule](../TensorFrontier/RectSchedule.lean) and [SingleRectangles](../TensorFrontier/SingleRectangles.lean).

When comparability fails, the witness for item 4 has **one simple bipartite graph per instance**. It has no bounded-width presentation even if the presentation need only agree on the Boolean cube. The result applies in particular over $\mathbb Q$. [Lean statement on all pairs](../TensorFrontier/SingleImplications.lean)

### Relation to the literature

The comparison is with A. Dawar, B. Pago and T. Seppelt, [*Symmetric Algebraic Circuits and Homomorphism Polynomials*, arXiv:2502.06740v4](https://arxiv.org/pdf/2502.06740v4). We read the dimensions as independently quantified and the common polynomial as a polynomial in their sum. The distinction matters with both dimensions tending to infinity.

| Statement in that version | Consequence under this reading |
| --- | --- |
| [Theorem 1.1, p. 3](https://arxiv.org/pdf/2502.06740v4#page=3) | The implication from presentation to polynomial gate orbits holds. The reverse implication fails on all pairs. Theorems A and B give two precise alternatives. |
| [Lemma 2.4(1), p. 8](https://arxiv.org/pdf/2502.06740v4#page=8) | A bound by a polynomial in $n+m$ does not give separate small-index estimates in the two groups. |
| [Theorem 5.2(1), p. 29](https://arxiv.org/pdf/2502.06740v4#page=29) | A polynomial global orbit bound does not imply bounded counting width on all pairs, even on simple graphs. |
| [Theorem 6.1, p. 32](https://arxiv.org/pdf/2502.06740v4#page=32) | Conditions 4 and 5 can hold while 1, 2 and 3 fail. Our total-size bound already depends polynomially on $n+m$ alone. |

For the group-theoretic issue, let the small side have size $s$, with $s\ge 3k$. A gate indexed by a $k$-subset of that side can have orbit $\binom{s}{k}\le s^k$. Fixing fewer than $k$ names leaves a transposition exchanging an unnamed member with an unnamed nonmember. This is a concrete obstruction to a uniform support bound. For example, take one product gate per such subset, multiplying the entries in those rows and all columns, and sum the products. These gates have distinct child sets, so every extension is unique. At sizes where $s^k\le N+1$, all orbits are polynomial in $N$, including those of input gates. Let $k$ grow, using the zero polynomial at other sizes. This explains the issue in the step from an index bound in the product group to one in each factor. The formal counterexample below goes further by ruling out *any* bounded-width presentation for the computed polynomial.

The comparison concerns the printed quantifiers. If polynomial comparability is an intended standing convention, the affirmative global characterization applies. No conclusion about a square-matrix theorem or the authors' intended conventions follows from an unbalanced example.

## A single-pattern counterexample

For each pair choose the largest integer $k\ge0$ with

$$
k\,2^k\le s,\qquad s^k\le N+1 .
$$

The choice $k=0$ is always available. Let $P=\operatorname{hom}_{K_{k,k},n,m}$. If the schedule is noncomparable, these $k$ are unbounded. For every fixed $b$, take $H=b2^b$ and $p=b$ in the negation of comparability. Some index has $s\ge H$ and $N>s^b$, so $k\ge b$. For a concrete sequence one can use $n=b2^b$ and $m=n^b$ for $b\ge2$. Then $k=b$.

**Small symmetric circuits.** Suppose $n=s$. Once the images of the left vertices have been chosen, the right vertices can be assigned independently. Thus

$$
P(X)=\sum_{x\in[n]^k}
  \left(\sum_{j=1}^{m}\prod_{i=1}^{k}X_{x_i,j}\right)^k.
$$

There are at most $N+1$ outer choices, and the work per choice is polynomial in $N$, including multiplicities of wires. The other orientation follows by transposition. Every row or column permutation permutes the expression. Share all equal subexpressions at a given depth, preserving the multiplicities of their uses. Every gate is reachable from the output. The depth from the output is preserved, and induction from the leaves forces each image from its label and multiset of children. This gives rigidity. At $k=0$ the expression is the constant one. [SingleUpper](../TensorFrontier/SingleUpper.lean) and [RectCompilation](../TensorFrontier/RectCompilation.lean)

**Large counting width on simple inputs.** Fix $d$ with $d+1<k$. On each side place $k2^k$ vertices $(i,a)$ with color $i\in[k]$ and word $a\in\mathbb F_2^k$. Pad all other positions by isolated vertices. A charge $c\in\mathbb F_2^k$ determines adjacency between $(i,a)$ on the left and $(j,b)$ on the right.

- If $i=j$, require $a=b$ and $\sum_{\ell\ne i} a_\ell=c_i$.
- If $i\ne j$, require $a_j=b_i$.

For each subset $W\subseteq[k]^2$ of ordered color pairs, remove every edge whose color pair belongs to $W$. Write $X_{c,W}$ for the resulting zero-one matrix. The color names need no predicates in the input.

Compare charge zero with charge one at a single color. For every $W$ the two boards agree on all counting sentences using at most $d$ variables. Here is the bijection argument. Translate the words of each color $i$ on both sides by the same row $D_i$ of bits. Maintain the prescribed off-diagonal row parities $c_i$ and the equalities $D_{ij}=D_{ji}$ among visible colors. For the next move, keep every visible row fixed, enforce symmetry with these rows in every other row and correct the parity of each invisible row at another invisible column. There are at least two invisible colors. This defines a bijection **before** the new vertex is chosen. The condition on all visible pairs survives and the chosen colors do not change. The same bijection works with the disabled pairs and fixes unused positions. Induction over formulas, using the bijection at counting quantifiers, proves the assertion. [ParityRows](../TensorFrontier/ParityRows.lean), [ParityGame](../TensorFrontier/ParityGame.lean), [SinglePalette](../TensorFrontier/SinglePalette.lean)

Now form

$$
A_c=\sum_{W\subseteq[k]^2}(-1)^{\lvert W\rvert}
                    P(X_{c,W}).
$$

A homomorphism survives this alternating sum precisely when it uses every ordered pair of colors. Its contribution is then one. Thus on each side we may select an image of each color, and all cross pairs between the selected images are adjacent. The diagonal tests identify the two selected words of each color. The off-diagonal tests make the array of words symmetric away from its diagonal. The total prescribed parity must therefore be zero. For charge zero the all-zero words work, so $A_0>0$. For a single odd charge $A_c=0$. At least one pair of individually indistinguishable boards must give different values of $P$. This proves that the counting width is at least $k-1$ whenever $k\ge2$. The arithmetic used in the test is over the integers and the two distinct counts stay distinct in every characteristic-zero field. [SingleSieve](../TensorFrontier/SingleSieve.lean), [SingleLower](../TensorFrontier/SingleLower.lean)

Any width-$w$ presentation is invariant under counting equivalence using $w+1$ variables. This follows by evaluating along a tree decomposition, retaining the bag assignments while summing forgotten vertices. The checked rectangular proof embeds the two sides into a larger square as described below. Consequently the witness also rules out agreement with such a presentation on the Boolean cube. It proves the necessity in Theorem B. A second example uses *injections* into the two sides and has a different counting-width proof, via [RectBiclique](../TensorFrontier/RectBiclique.lean) and [RectPresentations](../TensorFrontier/RectPresentations.lean).

## Proof of the characterizations

### A support bound that can be applied twice

A support of an object acted on by permutations is a set of names whose pointwise stabilizer fixes that object. Name either rows or columns when considering just one factor. In the square construction one may name positions of either sort. A permutation need not fix the names individually in order to fix the object.

The following elementary argument is useful since the objects in the induction will be **multisets of computed values**. Suppose that whenever $\pi v\ne v$, one can find at most $c$ names such that

$$
\sigma v\ne \pi\tau v
$$

for all $\sigma,\tau$ fixing those names. If the orbit has at most $r^b$ elements on a set of size $r$ per sort, for fixed $b,c$ and all sufficiently large $r$, the object has a support of size at most $2b$ for two sorts. One sort is a special case with a trivial second action.

Indeed, start with no fixed names. If the current names do not suffice, choose a moving $\pi$ fixing them. After adding the witness names, the new stabilizer orbit and its $\pi$-translate are disjoint subsets of the old one. Each step therefore at least halves the orbit size. This gives a support of size $O(\log r)$. Two minimum-cardinality supports of this size agree. To see the intersection property, use one spare point outside their union in each relevant sort. A transposition outside the intersection either fixes one of the sets pointwise or factors through transpositions using the spare point that each fix one of the sets pointwise. The pointwise stabilizer of the intersection is generated by these transpositions.

A minimum support is thus carried to the corresponding minimum support under every permutation. If it contains $b+1$ names in one sort, moving those names out to new positions alone gives at least $\binom{r-O(\log r)}{b+1}$ different images, too many. Lean uses finite binomial estimates in [LeastSupport](../TensorFrontier/LeastSupport.lean), [SupportImages](../TensorFrontier/SupportImages.lean) and [OrbitGrowth](../TensorFrontier/OrbitGrowth.lean).

For a multiset of objects of bounded support, a change in the multiset changes the multiplicity of some object. Fix supports of that object and of its preimage. This witnesses the displayed inequality, using at most twice the previous support bound. In particular, the orbit argument restores the same bound at each new level once the threshold for $r$ is large enough. See [GateSupports](../TensorFrontier/GateSupports.lean).

### From circuits to a bounded-width presentation

Interpret each gate as an $F$-valued function on rational input matrices. A variable permutation transports these functions and the multisets of functions at the children, whatever extensions were chosen. The image of the gate determines the transported multiset. Consequently the multiset has at most as many images as the gate. This avoids assuming a group action on gates in a nonrigid circuit. The proof is in [RectEvaluation](../TensorFrontier/RectEvaluation.lean) and [RectSides](../TensorFrontier/RectSides.lean).

Apply the preceding support argument separately on rows and columns. Constants and entries start the induction. Suppose the orbit bound on each sufficiently large side of size $r$ is at most $r^b$. For a common threshold $H$ one can retain at most $2b+1$ names on a side of size at least $H$, and every name on smaller sides. The multiset argument applies since the children already have such supports, and taking a sum or product preserves any support of the multiset. Denote a uniform bound for the total support size by $w$. The implementation takes $w=2(2b+1+H)$. See [SeparateSupports](../TensorFrontier/SeparateSupports.lean) and [RectSimulate](../TensorFrontier/RectSimulate.lean).

**How to eliminate names.** Use a square of side $N=n+m$, with a copy of the disjoint union of the two index sets on each side. Put $X$ into the block from the original rows to the original columns and put zero elsewhere. Call these row and column positions live and the other positions dummy. A pair of permutations acts by the same block-preserving permutation on both copies. Evaluating after this substitution is an algebra homomorphism. A homomorphism sum from a pattern with no isolated vertices restricts to the original rectangular sum, since any assignment outside the live block contributes zero. [RectShadow](../TensorFrontier/RectShadow.lean), [RectSquareHom](../TensorFrontier/RectSquareHom.lean)

The square expressions of [Expressions](../TensorFrontier/Expressions.lean) permit constants, addition, multiplication, multiplication by an entry with named arguments, renaming and summation over a name. A summation can leave at most $2w$ free names. For a live set $S$ of at most $2w$ names, take the algebra $\mathcal A_S$ of restrictions of expressions of this budget with free names in $S$, evaluated at their named positions. It is closed under addition, multiplication and field scalars. Enlarging $S$ only enlarges the algebra.

If $S\subseteq T$ and $v\in\mathcal A_T$, the average of $v$ over the rectangular permutations fixing $S$ belongs to $\mathcal A_S$. Here is the step that handles unequal dimensions. To forget a name in $T\setminus S$, sum over currently available live values of its sort. Ordinary summation already gives all values. Subtract the values taken by the other names of that sort by identifying names. Subtract the dummy values by erasing that free name in the expression. Its entry occurrences evaluate to zero, but summands independent of it survive. This erasure is proved by structural induction, pulling back the erased set under a renaming and removing rebound names from it under a sum. Divide by the number of available live values, which is positive because the old value is available. Exchanging the old value with a new one fixes the remaining names. This operation preserves the average over the permutations fixing $S$. Repeat until the free set is $S$. Every expression at that stage is itself invariant under that stabilizer. [RectDeleteNames](../TensorFrontier/RectDeleteNames.lean), [RectLiveSum](../TensorFrontier/RectLiveSum.lean), [RectExchange](../TensorFrontier/RectExchange.lean), [RectAverages](../TensorFrontier/RectAverages.lean)

**How to handle products.** At a gate let $S$ support the multiset $B$ of child values. A child's support together with $S$ uses at most $2w$ names. Apply the averaging step to each power of the child value. For every positive integer $j$ this puts the power sum

$$
\sum_{v\in B}v^j
=\sum_{v\in B}\operatorname{avg}_{S}(v^j)
$$

in $\mathcal A_S$, since the stabilizer permutes the multiset. This gives a sum gate at $j=1$. Newton's identities give the product as the elementary symmetric polynomial of highest degree. The averaging and power-sum arguments use characteristic zero. Neither fan-in nor the number of gates is bounded here. The output is invariant, so its average over the full group is the output itself and belongs to $\mathcal A_\varnothing$. [RectPowerSums](../TensorFrontier/RectPowerSums.lean), [SymmetricProducts](../TensorFrontier/SymmetricProducts.lean)

The closed square expression expands into a linear combination of homomorphism polynomials of bounded treewidth. In this expansion the active names form the boundary, multiplication joins at common names, and summation forgets a boundary vertex. The square proof is [SymmetricLower](../TensorFrontier/SymmetricLower.lean). Restriction gives the desired rectangular presentation, first on rational tables and then as a formal polynomial identity by the infinitude of the rational subfield. See [RectTransfer](../TensorFrontier/RectTransfer.lean).

### From a presentation to circuits

Take the very same patterns and coefficients on the square of side $N$. The tree-decomposition dynamic program of [SymmetricUpper](../TensorFrontier/SymmetricUpper.lean) gives polynomial gate orbits there. Each gate has an invariant color and an ordered list of optional names. Together they identify the gate. A change of the list can be witnessed by a single occupied slot, so the support bound gives a constant number of names determining the image of any gate. This avoids any length restriction on the list. [Addresses](../TensorFrontier/Addresses.lean), [RectCodes](../TensorFrontier/RectCodes.lean)

Unroll the circuit to the depth of the output, adding unary sums to put all inputs at the same depth. Replace dummy entries by zero. At every depth relabeling agrees with relabeling in the original circuit, even if the original levels were not preserved. Every subexpression comes from an original gate at some depth or from a padded input. Its image is therefore determined by a bounded number of names. Sharing identical expressions gives a rigid circuit as before. A row permutation changes each name in at most $n+1$ ways, counting a marker for a fixed column position. There are at most $m+1$ choices for a column permutation and at most $N+1$ for an arbitrary pair. Raising these bounds to the constant support size proves Theorem A. [RectRoll](../TensorFrontier/RectRoll.lean), [RectDepth](../TensorFrontier/RectDepth.lean), [RectEncoding](../TensorFrontier/RectEncoding.lean), [RectConstruction](../TensorFrontier/RectConstruction.lean)

### Finishing Theorem B

On a comparable schedule the global orbit bound yields a power of the size of each sufficiently large side. If both sides are large this follows from $N\le s^p$. If only one is large, the other is below a fixed threshold, so $N$ is at most twice the large side. Name every point of the smaller side when it is below threshold. This is why no polynomial comparison is needed in that case, even though its raw orbit bound in terms of $N$ may be very large. [RectWidth](../TensorFrontier/RectWidth.lean)

The circuit-to-presentation argument now applies. Bounded presentation implies bounded counting width on rational matrices. In the square embedding each vertex is an original vertex together with the choice of copy. That choice is tracked outside the logical variables. Each counting move on the square is the sum of the two corresponding counts on the original domain, so indistinguishability is preserved with the same number of variables. Apply the square evaluation theorem to each term and then restrict. See [RectSquareLogic](../TensorFrontier/RectSquareLogic.lean), [CountingPlan](../TensorFrontier/CountingPlan.lean) and [RectPresentations](../TensorFrontier/RectPresentations.lean). The single-pattern counterexample proves the converse dimension requirement simultaneously for all the implications above.

## Checking the proof

The single-pattern circuit construction, the zero-one separation, and the exact schedule tests for counting width are in the Mathlib-only scope. The characterization by treewidth is in the core scope. No spectral existence theorem, external circuit lower bound, or complexity assumption is needed. See the [build guide](BUILD.md) and [verification record](../STATUS.md). The Lean statements concern the definitions in these files. The comparison with published formulations is a mathematical interpretation for review.
