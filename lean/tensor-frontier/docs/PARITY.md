# A deterministic numerical gap from bounded-degree Label Cover

The main theorem is [`Cubic.Parity.Projection.EdgeList.Source.numerical`](../TensorFrontier/EdgeAccuracy.lean). It concerns graph descriptions of tensors of growing order, over any field. Each vertex has three incident edges, so an index of the binary graph tensor has dimension eight. The output graph is simple, cubic and triangle-free. The allowed relative error is $10^{-4}$. One can instead require any fixed positive girth bound $g$, with error $1/(1000(c_g+1))$ for the constant below. [A stronger promise](#errors) also allows sublinear additive error.

The result applies separately to the cut, two geometric optima, and the four rank exponents. [CutPromise](../TensorFrontier/CutPromise.lean) defines a decision problem for each. On a promised input **every** estimate in the indicated interval gives the same answer to a rational comparison. An algorithm for just one objective would therefore decide its promise problem.

**Proof boundary.** The main theorem assumes [`Projection.EdgeList.Source`](../TensorFrontier/EdgeSource.lean). This is bounded-degree Label Cover on a list of edges with binary endpoint names, in the fixed word model below. Hardness of the source problem is external. Lean checks alphabet padding, the two polynomial-time machines that build the table, its expansion into fixed blocks, the four-query calculation, bounded occurrences, regularization, existence of the auxiliary graphs, exact cut identities and the remaining polynomial-time maps and comparisons. The finite existence argument requires no random choices during the reduction. The proof uses no Max-Cut hardness assumption.

<a id="cover"></a>

## The starting theorem and the input convention

We use **Vincent Cohen-Addad, Karthik C. S. and Euiwoong Lee**, [*Johnson Coverage Hypothesis: Inapproximability of k-Means and k-Median in ℓₚ-Metrics*, SODA 2022](https://epubs.siam.org/doi/10.1137/1.9781611977073.63), Theorem A.5, also [full version, Definition A.7 and Theorem A.8, p. 48](https://arxiv.org/pdf/2111.10912#page=48). Only the ordinary soundness assertion of the first sentence of Theorem A.8 is needed. The Johnson Coverage Hypothesis and the additional weak satisfaction assertion play no role.

A bipartite graph has a projection $\pi_e:X\to Y$ on each edge $e=(u,v)$. A labeling chooses one $j_u\in X$ at every source and one $i_v\in Y$ at every destination. The edge is satisfied if $\pi_e(j_u)=i_v$. Apply the theorem with $\varepsilon=1/250000$. There are constant bounds on the degrees and alphabet sizes for which it is NP-hard to distinguish

* a labeling satisfying every edge, from
* a graph on which every labeling satisfies at most $1/250000$ of the edges.

### From a list of edges to a table

The [input](../TensorFrontier/EdgeSource.lean) has a positive number $s$ of edges. All vertex names on either side have the same bit length $w$ within that instance. The sides are separate, so a name may occur on both sides. The header has $s$ count symbols, the bits of $s-1$ in least-significant-bit order and a delimiter. The rest consists of $s$ records. Each starts with one projection symbol, including the two label-set sizes. The next $w$ symbols are the paired bits of the destination and source names. With degree bound $D$ and label-set sizes between $1$ and $k+1$, the alphabet of these words is fixed. The reduction receives no degrees, port numbers, edge-pair flags or assignments.

This is a representation convention for the published theorem. Both parts of each pair can use ordinary binary vertex numbers, extended by zeros to common length. For example, within each side number the nonisolated vertices from $0$ and take $w$ large enough for the larger side. A record has a projection of bounded size, and repeating the count in unary takes linear space in the number of edges. Removing isolated vertices preserves the promise because an assignment extends arbitrarily to them. The equivalence of standard input conventions and the choice of a two-stack machine to express polynomial time are external. No analogous equivalence for a specialized downstream encoding is needed.

[EdgeAlphabet](../TensorFrontier/EdgeAlphabet.lean) changes both label sets to a common set of $k+1$ elements by a letterwise substitution. For each original set $Z$ use inclusion $i_Z$ and a retraction $p_Z$ that sends an out-of-range label to the largest original label. Replace $\pi_e$ by $i_Y\circ\pi_e\circ p_X$. A perfect labeling lifts by the inclusions. Projecting a padded labeling by the retractions preserves every edge it satisfies, which gives the required soundness direction.

[EdgePorts](../TensorFrontier/EdgePorts.lean) sets the port of an edge at an endpoint to the number of earlier records with that same endpoint. These indices are strictly increasing within each vertex. Their ranges have total size $s$, so they give a bijection from edges to incident slots. [EdgeInterpretation](../TensorFrontier/EdgeInterpretation.lean) transports the two promises between binary names and this finite game.

Here is how the [two machines](../TensorFrontier/EdgeBridge.lean) obtain this information. Each works by finite-state passes over the list of records. For a selected record, one forward pass reads the rightmost unprocessed bit pair. A backward pass compares it with the corresponding pair at every record and updates two equality flags. After $w$ such pairs of passes the flags test exact equality of the two endpoint names. Four more passes per record detect the end, collect a finite summary, emit output and restore the tape. A last pass detects that all records have been processed.

* The [first machine](../TensorFrontier/EdgeAnnotate.lean) counts all matching endpoints and matching endpoints among earlier records. Each [counter](../TensorFrontier/EdgeCounts.lean) saturates at $D$. The degree bound ensures that saturation never loses a required count. The output adds the degrees and ports and copies the identifiers.
* The [second machine](../TensorFrontier/EdgeConvert.lean) repeats the comparisons. It emits the two projections and, whenever the endpoints agree on one side, their common degree and their two ports. Equality of the source and its port tests equality of the edges. The output is the [unpadded table](../TensorFrontier/ExpandBlocks.lean) with one cell per ordered edge pair and a terminator after each row.

For a word of length $L$ the body has $s(w+1)$ cells. Either machine uses $1+s(4+2w)$ passes. The [two-stack implementation](../TensorFrontier/EdgeExecution.lean) costs one step per cell and one step for each turn or halt, plus the initial header scan. [The bound](../TensorFrontier/EdgeQuadratic.lean) is $5(L+1)^2$ steps per machine. [EdgeBridge](../TensorFrontier/EdgeBridge.lean) proves both the transfer of NP-hardness to `BoundedCover` and disjointness of the original promises. Disjointness requires no hardness hypothesis. [RecoverGame](../TensorFrontier/RecoverGame.lean) and [GameValidity](../TensorFrontier/GameValidity.lean) establish the corresponding disjointness for the unpadded table.

### The padding computation

Starting with this same table, every choice of the constants in the later reduction gives an intermediate padded word. For positive integers $a,b,c$ and positive rational $u$, [`Game.word`](../TensorFrontier/GameWord.lean) has a unary size $sabc$, a positive rational $us$ in the binary convention below and a square table with $sabc$ rows. Its row and column indices are each an edge and a local address in $[a]\times[b]\times[c]$. An expanded cell records both addresses, equality of the expanded indices and the original edge-pair view.

[UnpaddedTable](../TensorFrontier/UnpaddedTable.lean) gives the finite control of a two-stack machine which makes the following expansion.

1. Repeat each unary count symbol $abc$ times. Write $u=(h+1)/(d+1)$. To multiply the numerator by $s$ in the predecessor convention, start with carry $h$. On an input bit $b_0$, divide the sum of the carry and $(h+1)b_0$ by two. Output the remainder and use the quotient as the next carry. It is always at most $h$. At the delimiter emit the final carry and the fixed bits of $d$. [HeaderScale](../TensorFrontier/HeaderScale.lean) proves the identity for the represented integer.
2. Visit each row once for each row address. Expand a cell into a fixed list of letters in column-address order. A return pass restores the input row for the next visit or discards it after its final use. Every visit costs twice the length of the row including its terminator. [TableProgram](../TensorFrontier/TableProgram.lean) proves a linear step bound with constant $2abc+2$. [GameExpansion](../TensorFrontier/GameExpansion.lean) proves equality with the required word, including the diagonal flags and the rational header.
3. [ComposeWords](../TensorFrontier/ComposeWords.lean) stores the output of a first machine below its working cells and transfers it to the second. [RunWords](../TensorFrontier/RunWords.lean) bounds the extra time by a quadratic polynomial in input length and first running time. [`NPHard.post`](../TensorFrontier/WordReduction.lean) proves that a polynomial-time computation correct on the promise preserves hardness. The second program can behave arbitrarily off the promise.

[`precompute`](../TensorFrontier/PlainCover.lean) and [`padding`](../TensorFrontier/CoverAccuracy.lean) therefore prove the family of padded promises [`LabelCoverInput`](../TensorFrontier/ProjectionGap.lean) from the intermediate table problem [`BoundedCover`](../TensorFrontier/PlainCover.lean).

## How a projection gives four parity queries

Give each destination a Boolean table $A$ indexed by bit vectors on $Y$, and each source a table $B$ indexed by bit vectors on $X$. For a fixed edge, choose independent uniform vectors $f,f'$ on $Y$, $z$ on $X$, and $w\in\{0,\ldots,999\}^X$. Put $\mu_j=[w_j=0]$ and

$$
z'=\mathbf1\oplus(f\circ\pi_e)\oplus(f'\circ\pi_e)\oplus z\oplus\mu.
$$

The [test](../TensorFrontier/ParityQueries.lean) accepts when $A(f),A(f'),B(z),B(z')$ have odd parity. If the labels satisfy the edge, let each table read its chosen coordinate. The parity is $1\oplus\mu_{j_u}$, giving [acceptance $999/1000$](../TensorFrontier/TruthTable.lean). This is a version of Håstad's four-query argument. Below the whole calculation is proved directly for arbitrary finite projection maps.

For soundness use the signs $(-1)^{A(f)}$ and $(-1)^{B(z)}$. Let $\widehat A(t),\widehat B(t)$ denote Walsh coefficients of the sign functions, with expectation normalization. A mask $t$ is a subset of coordinates and $\chi_t$ multiplies the signs at those coordinates. Write $\pi_2 t$ for the set of labels in $Y$ with an odd number of preimages in $t$. Thus $\chi_t(f\circ\pi_e)=\chi_{\pi_2 t}(f)$. With $\rho=499/500$ and edge acceptance probability $p_e$, Lean proves

$$
1-2p_e=\sum_{t\subseteq X}\widehat B(t)^2\widehat A(\pi_2 t)^2(-1)^{|t|}\rho^{|t|}.
$$

Expand the last answer by [Walsh inversion](../TensorFrontier/WalshTable.lean). Taking the three uniform vector averages gives one more coefficient of $B$ and two of $A$. The [noise average](../TensorFrontier/TableNoise.lean) gives $\rho^{|t|}$. See [the calculation](../TensorFrontier/QueryBias.lean) and [the projection identity](../TensorFrontier/FiberSign.lean).

Here is why the negative terms force an actual labeling to perform well.

1. By Parseval, the squared coefficients of each table sum to one. At a source, sample a mask with those weights and then take a uniform coordinate in it, discarding the mass of the empty mask. At a destination, sample a mask with the corresponding weights and take a fixed coordinate in it, using a default label if it is empty. The [weights](../TensorFrontier/TableLabels.lean) depend only on the vertex's own table.
2. Only odd masks $t$ can contribute positively to $2p_e-1$. For each such mask, $\pi_2 t$ is nonempty. The coordinate chosen for $\pi_2 t$ has at least one preimage in $t$. If the sampled masks are $t$ and $\pi_2 t$, the chance of matching is at least $1/|t|$. Since $|t|\rho^{|t|}\le 500$, the [termwise bound](../TensorFrontier/ProjectedLabel.lean) gives [$2p_e\le 1+500q_e$](../TensorFrontier/QuerySound.lean), where $q_e$ is the match weight of the two independent choices.
3. [ChooseLabels](../TensorFrontier/ChooseLabels.lean) first chooses a best source label at each vertex against the destination weights, then a best destination label against the chosen sources. This gives a single labeling satisfying at least $\sum_e q_e$ edges, even with the discarded mass. In the low case the mean acceptance is therefore at most $(1+500/250000)/2=501/1000$.

## Turning the test into an actual list of equations

Enumerate all $C=2^{2|Y|+|X|}1000^{|X|}$ coin choices for each edge. This gives $sC$ tests unweighted, with positions counted separately even when bits coincide. Each bit at a destination occurs exactly $2C/2^{|Y|}$ times per incident edge. At a source it occurs $2C/2^{|X|}$ times per incident edge, since $z\mapsto z'$ is an involution for fixed $f,f',w$. The sum of these two numbers times $D$ is a common bound on occurrences. [QueryPositions](../TensorFrontier/QueryPositions.lean), [QueryIndex](../TensorFrontier/QueryIndex.lean) and [CountQueries](../TensorFrontier/CountQueries.lean) give the occurrence bijection, including the local numbering, and the exact satisfied count.

For parameters $r,\ell,c_0$ of the next stage, take block dimensions $C,4,|\mathrm{Batch}(r,\ell)|$ and rational scale $4rCc_0$. Thus the input header already has the length and rational value for the next word. [QueryCell](../TensorFrontier/QueryCell.lean) computes the output data for a pair of positions using just one input letter. [`Game.translate`](../TensorFrontier/ProjectionWord.lean) proves equality of the complete words under this letter map. [`Projection.parity`](../TensorFrontier/ProjectionGap.lean) then proves the parity premise used below. All the tables in the alphabet are finite and fixed independently of $s$. Their sizes make this an asymptotic reduction.

<a id="parity-source"></a>

## The intermediate promise and an alternative source

Start with a nonempty list of $n$ tests of the form $x_0\oplus x_1\oplus x_2\oplus x_3=1$. An occurrence means a position, even when two positions in one test use the same variable. For a universal constant $B$, each variable occurs at most $B$ times. The hard promise is

* **Yes** — some assignment satisfies at least $999n/1000$ tests.
* **No** — every assignment satisfies at most $501n/1000$ tests.

The proof above supplies this premise in Lean. An alternative is to start at [`Bounded.HastadInput`](../TensorFrontier/OccurrenceGap.lean) itself and apply [`Bounded.numerical`](../TensorFrontier/ParityHardness.lean). The external derivation for this alternative uses **Johan Håstad**, *Some Optimal Inapproximability Results*, JACM **48**(4), 2001, pp. 798–859, [Theorem 5.6 with the four-query test and Lemmas 5.7–5.8, pp. 823–825](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=26). The printed theorem gives a ratio. The particular thresholds and the occurrence bound follow from its construction, as follows.

1. [Theorem 2.24, p. 807](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=10) starts from an NP language and produces a three-literal formula with each variable occurring exactly five times. It is satisfiable in the yes case and at most a universal fraction $c<1$ satisfiable in the no case. A vacuous satisfiable instance can be dealt with by outputting a fixed satisfiable equation.
2. Take $\varepsilon=1/1000$ and $\delta=2/1000$. By [Lemma 3.2, p. 815](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=18), choose a constant repetition number $u\ge 1$ for which the no-case bound on success in the parallel game is below $2\varepsilon\delta$. Apply the test $L^\varepsilon_{2,-1}(u)$ from Theorem 5.6. Lemma 5.7 gives acceptance at least $1-\varepsilon$ for a correct proof. Acceptance above $(1+\delta)/2$ in the no case would give a strategy contradicting Lemma 5.8 and the choice of $u$.
3. Use a variable for each proof bit accessed. The product of four signs must equal $-1$, exactly odd Boolean parity. Use the test without folding over true. No common extra parity variable is added. For the conversion from probabilities to equations see [the proof of Theorem 5.4, pp. 821–822](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=24), to which the proof of 5.6 refers.
4. Enumerate the ordered $u$ sampled clauses, with a distinguished occurrence in each. These outer choices are equiprobable. For each one the remaining random functions and noise have a constant number of outcomes with rational probabilities. The two variable sets $U,W$ have sizes at most $u,3u$. Thus a **single constant** $T$ clears all the conditional denominators. Make $T$ equations per outer choice, with multiplicities proportional to those probabilities. The satisfied fraction is exactly the acceptance probability. Enumeration is deterministic and polynomial in the formula size.
5. A fixed proof bit belongs to a table labeled by $U$ or by $(W,h)$. In every outer choice accessing the bit, each sampled clause meets that table's variable set. For $U$ the distinguished variable witnesses this. For $W$ the whole clause lies in the set. At most $15u$ clauses meet any such fixed set, so at most $(45u)^u$ ordered outer choices can access the bit. Each contributes at most $4T$ positions. One may take $B=4T(45u)^u$ with separate table labels. Any identification of queries inside a table leaves the bound intact.

This uses bounded incidence of the input formula as well as the locality of the four queries. An approximation ratio alone would not imply the required occurrence bound.

## Encoding the input

[WordMachine](../TensorFrontier/WordMachine.lean) defines polynomial-time word maps using finite control and two stacks. The left and right parts of a Turing tape can be kept on these stacks. Conversely a multitape machine can operate them with its heads at the tops. See [the model and reductions](../REFERENCES.md#cubic-approximation).

[`Bounded.question`](../TensorFrontier/OccurrenceGap.lean) uses three fixed parameters, a positive integer $r$, a number $\ell$ of checkers per contact, and a positive rational $c$. The premise requires the same $B$ for every choice of these constants. All are fixed **before** varying the instance. For $m=4rn$ the word contains

* a unary size $N=(48+8\ell)m$ and the positive rational $cm$ in two binary fields, with one subtracted from each of the numerator and denominator before writing the fields,
* an $N\times N$ table indexed by the $4n$ original positions and a finite set of local labels.

Each position names a future variable copy. The local labels list positions in $r$ test blocks and one variable block. Entries give diagonal flags and local coordinates. Within either kind of block the variable information is just equality of the appropriate block indices. Across kinds, the entry records the repetition label and, for each input of the original test, whether it uses the variable at the other position. When it does, the entry also gives the degree and the two ranks in that variable's occurrence list. See [OccurrenceMatrix](../TensorFrontier/OccurrenceMatrix.lean), [OccurrenceWord](../TensorFrontier/OccurrenceWord.lean) and [ParityIndex](../TensorFrontier/ParityIndex.lean).

A deterministic scan of an ordinary equation list can assign ranks in order of appearance and fill all these entries in polynomial time. The entries recover equality of variables between positions. The only arbitrary enumerations are on sets of **constant** size. There is no solution, matching, or cut in the source encoding. The argument that the usual PCP theorem can be used in this convention is part of the external hypothesis. Lean proves the later maps by composing fixed substitutions of output letters, including [`Bounded.compile`](../TensorFrontier/OccurrenceWord.lean) and [`Form.translated`](../TensorFrontier/ParityProgram.lean).

## Regularizing occurrences without losing the gap

Choose $r\ge 25$ divisible by $B!$ and put $d=4r$. Replace a variable of degree $e$ by $e$ clones, one for each occurrence. Repeat every equation $d$ times. For each $e$ fix a bijection from repetition labels to pairs $(j,t)$ with $e$ choices of $j$ and $d/e$ choices of $t$. At occurrence $i$ and repetition $(j,t)$ use clone $j$ in slot $(i,t)$. This exchanges $i$ and $j$, so every slot is used once.

At any fixed repetition every original variable reads the same clone everywhere. Thus any assignment to the clones induces one original assignment per repetition. Conversely an original assignment can be copied to all clones. The optimum satisfied fraction is unchanged, including for equations with repeated variables. The new instance has $m=4rn$ equations and $4n$ variables of degree $d$.

See [OccurrenceCopy](../TensorFrontier/OccurrenceCopy.lean), [OccurrenceScore](../TensorFrontier/OccurrenceScore.lean) and [`Bounded.regularize`](../TensorFrontier/OccurrenceGap.lean).

## A bipartite graph for one variable

Use a cycle with $2d$ distinguished vertices called contacts, and twelve intermediate vertices called checkers between each consecutive pair of contacts. The cycle has $26d$ vertices. Its two shores alternate, so each has $d$ contacts and $12d$ checkers. Connect the two sets of checkers by a perfect matching. Parallel edges are allowed at this stage. We need every cut to have at least as many crossing edges as the number of contacts on its minority side.

[`Amp.amplifier`](../TensorFrontier/Amplifier.lean) proves existence for every $d\ge 100$. Here is the counting proof.

1. Suppose a cut violates the requirement. Write $s$ for the number of crossing cycle edges, $k$ for the number of crossing matching edges and $p=s+k$. Each side contains at least $p+1$ contacts, so $p<d$. Record one initial color, the crossing cycle edges and the domain endpoints of crossing matching edges. There are at most $2\binom{38d}{p}$ such records.
2. The initial color and cycle marks recover every color. The matching marks then prescribe the inverse image of the selected checker set on the other shore. If that set has size $j$, the fraction of permutations satisfying this constraint is at most $1/\binom{12d}{j}$. See [RimMarks](../TensorFrontier/RimMarks.lean) and [PermEvent](../TensorFrontier/PermEvent.lean).
3. On either side of the cut, let $a$ count contacts and $b$ count checkers. Charge the six nearest checkers in each direction to each contact. Missing checkers require a change along the intervening path, with at most six charges per cycle edge. Thus $b\ge12a-6s$. The selected checker counts on the shores differ by at most $k$. Each is at least $(12(p+1)-6s-k)/2\ge3(p+2)$. Applying this also to the complement gives $\min(j,12d-j)\ge3(p+2)$. See [TwelveChecks](../TensorFrontier/TwelveChecks.lean) and [RimSpread](../TensorFrontier/RimSpread.lean).
4. Put $q=p+2$. Two successive binomial ratios give $1024\binom{38d}{p}\le\binom{38d}{q}$. The bounds in [RimBinom](../TensorFrontier/RimBinom.lean) give

$$
\binom{38d}{q}\le(114d/q)^q,\qquad
\binom{12d}{3q}\ge
\left(\frac{2(12d+1-3q)}{3q+1}\right)^{3q}\ge (5d/q)^{3q}.
$$

The first uses $e<3$ for Euler's number. The second bounds a factorial by pairing its factors about their mean. Since $2\le q\le d+1$ and $d\ge100$, one has $114q^2/(125d^2)\le19/20$. Thus [RimRatio](../TensorFrontier/RimRatio.lean) bounds the fraction of permutations excluded for a fixed $p$ by

$$
\frac{2\binom{38d}{p}}{\binom{12d}{3(p+2)}}\le
\frac1{512}\left(\frac{19}{20}\right)^p.
$$

Summing gives at most $20/512<1$. [RimExpansion](../TensorFrontier/RimExpansion.lean) obtains a single matching that works for all cuts. It depends only on the fixed degree. Its finite table can be built into the reduction.

Pair the contacts by occurrence, one on each shore. For a proposed cut, XOR every color with its shore bit. The number of edges crossing in these adjusted coordinates is exactly the number lost from the maximum possible internal cut in the original coordinates. By the property just proved, making all adjusted colors equal to a single bit changes at most that many contacts. Each contact has one external edge, so this normalization cannot lower the total cut. See [`Wheel.rounding`](../TensorFrontier/WheelCut.lean).

## Testing one equation

Use four six-cycles for the inputs and four squares for auxiliary bits. Positions 0 and 3 of each six-cycle connect to the two contacts of the corresponding occurrence. There is one edge from input cycle $i$ to auxiliary cycle $j$ for each of the sixteen pairs. With positions numbered from zero, the following lists specify both ends.

| Cycle | Positions in order of the four opposite cycles |
| --- | --- |
| Input 0 or 1 | 1, 5, 2, 4 |
| Input 2 or 3 | 2, 1, 5, 4 |
| Auxiliary 0 | 1, 3, 0, 2 |
| Auxiliary 1 | 0, 2, 1, 3 |
| Auxiliary 2 | 1, 0, 2, 3 |
| Auxiliary 3 | 0, 1, 3, 2 |

Remove the alternating sign from the colors around each cycle. A constant adjusted color cuts all internal edges. Choose the contact order so both pins request the same adjusted input $x_i$. When each cycle has constant adjusted color, the sixteen cross edges implement the four column masks $0000,1100,1010,0110$. For an odd input, each masked column is odd, so its best choice of auxiliary bit cuts three edges. For an even input exactly one mask yields a constant column up to complementation and the other three split evenly. The best totals are therefore 12 and 10.

It remains to justify this calculation for arbitrary colors. On a square a majority normalization changes at most as many positions as there are adjusted transitions. For a six-cycle with adjusted colors $z_0,\ldots,z_5$, desired value $x$ and $D$ adjusted transitions, there exists a bit $b$ with

$$
\sum_{j\in\{1,2,4,5\}}[z_j\ne b]+2[b\ne x]
\le D+[z_0\ne x]+[z_3\ne x].
$$

[CycleRounding](../TensorFrontier/CycleRounding.lean) verifies this finite statement in the kernel. Each changed endpoint costs at most one cross edge. The two units reserved for each wrong normalized input cover the possible change between the even and odd payoffs. This gives an upper bound attained by constant adjusted cycles with the requested input bits. Including the 40 cycle edges and eight pins, the exact optimum is **58 plus twice the truth value**. See [ParityLayout](../TensorFrontier/ParityLayout.lean), [ParityTable](../TensorFrontier/ParityTable.lean), [ParityScore](../TensorFrontier/ParityScore.lean) and [`test_maximum`](../TensorFrontier/ParityGate.lean).

## Totals and numerical comparison

With $\ell$ checkers per contact, a variable contributes $2d(1+\ell)$ vertices and $d(2+3\ell)$ internal edges. There are $4m/d$ variables and $m$ tests. If $K$ is the maximum number of true tests, [ParitySystem](../TensorFrontier/ParitySystem.lean) and [`Form.maximum`](../TensorFrontier/ParityMaximum.lean) give a loopless cubic multigraph with

$$
N=(48+8\ell)m,\qquad M=\operatorname{MaxCut}=(66+12\ell)m+2K.
$$

For $\ell=12$ this gives $N=144m$ and $M=210m+2K$. The low case has $M\le211.002m$ and the high case has $M\ge211.998m$. The [21-vertex replacement](PROOFS.md#cubic-objectives) gives value $30N+M$ on a **simple** triangle-free graph. Subtracting $30N$ from any relative-$10^{-4}$ estimate gives

$$
\begin{aligned}
\text{low case}&\quad \le (211.002+4531.002/10000)m=211.4551002m,\\
\text{high case}&\quad \ge (211.998-4531.998/10000)m=211.5448002m .
\end{aligned}
$$

Compare with $211.5m$. Tracking the actual $N/m$ makes this comparison possible. The rough bound $N\le M$ would lose too much accuracy. For the [fixed-girth construction](PROOFS.md#fixed-girth), the offset is $c_g N$ with $c_g=30(3s_g+1)$ and $s_g$ the auxiliary shore size. The stated tolerance leaves error at most $M/1000$ after subtraction. The same separating threshold works. [ParityThreshold](../TensorFrontier/ParityThreshold.lean) uses header multipliers $2115000/10031$ and $211500/1001$ to give that threshold with the existing comparisons. [ParityHardness](../TensorFrontier/ParityHardness.lean) proves both reductions.

<a id="errors"></a>

## Allowing additive error too

[`EdgeList.Source.accuracy`](../TensorFrontier/EdgeAccuracy.lean) strengthens both promises. For graph order $v$, objective value $P$, and the corresponding relative tolerance $\tau$, the new promise allows **every** output $x$ with

$$
|x-P|\le \max\{\tau P,\delta(v)\}.
$$

Here $\delta$ can be any prescribed nonnegative function with $\delta(v)=o(v)$. [`Budget`](../TensorFrontier/JointTolerance.lean) asks just for the one-sided estimate $\delta(v)\le\varepsilon v$ for all sufficiently large $v$, for each $\varepsilon>0$. This includes any fixed additive error by [`EdgeList.Source.additive`](../TensorFrontier/EdgeAccuracy.lean).

The estimates on the constructed graphs all concern their exact maximum cut. [CutDensity](../TensorFrontier/CutDensity.lean) gives $P\ge v$. Take a cutoff $L$ for $\varepsilon=\tau$. [LargeParity](../TensorFrontier/LargeParity.lean) forces $r\ge L$ during regularization, making the intermediate order and the final order at least $L$. Hence $\delta(v)\le \tau v\le\tau P$, so the previous comparison works for the entire required interval. The larger repeat count is a constant chosen for the reduction. The output alphabet, header convention and comparison are unchanged. For each promised accuracy this gives one reduction. No algorithm to compute a cutoff from an arbitrary function is assumed.

### A separate smaller construction

[`Bounded.six_checker`](../TensorFrontier/OccurrenceGap.lean) assumes `WheelExistence 6`. For context see **Piotr Berman and Marek Karpinski**, [*On Some Tighter Inapproximability Results*, extended version, Definition 2](https://theory.cs.uni-bonn.de/marek/publications/OSTIR.pdf#page=5) and [Remark 1](https://theory.cs.uni-bonn.de/marek/publications/OSTIR.pdf#page=11) on bipartite wheels. [DeterministicParity](../TensorFrontier/DeterministicParity.lean) computes $N=96m$ and $M=138m+2K$ in this variant and reaches the older Max-Cut ratio directly. The twelve-checker proof above establishes the tensor tolerance independently of this additional hypothesis.
