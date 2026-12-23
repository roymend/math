# Geometric topology

[Mathematics](../) · [Surface isotopy](surface-isotopy/) · [Links of surfaces](surface-links/) · [Degree-one maps](degree-one-maps/) · [Lean project](../lean/kirby-3-33/)

The six individual manuscripts address two questions in the Kirby problem list. The first five study when embedded surfaces can be moved onto one another (Problem 3.32 and extensions). The sixth studies what a degree-one map can do to Heegaard genus (Problem 3.33). The two arguments are independent.

**[Read the unified isotopy paper (PDF, 304 pages)](../collections/surface-isotopy/surface-isotopy.pdf)** · [Theorems A–E and reading guide](../collections/surface-isotopy/) · [Introduction](../collections/surface-isotopy/source/opening.tex) · [Source ZIP](../collections/surface-isotopy/surface-isotopy-source.zip)

The unified paper starts with the connected decision problem. Its introduction explains the five results and their dependencies. Chapters 0–17 give the connected argument. Chapters 18–21 develop the direct tests, the extension to links and the marked group diagram. The links below also give access to each earlier manuscript separately.

## Isotopy of connected surfaces in three-space and the three-sphere

**[Read the main manuscript (PDF, 253 pages)](surface-isotopy/isotopy.pdf)** · [Reading guide](surface-isotopy/) · [LaTeX source](surface-isotopy/source/) · [Bibliography](surface-isotopy/source/references.tex)

Given two embeddings of the same surface, can a continuous motion of the surrounding space carry one onto the other? What if we require only that the surface stay embedded as it moves?

The main manuscript proposes a **uniform decision algorithm for compact connected tame surfaces of arbitrary genus** in $\mathbb{R}^3$ and $S^3$. The inputs are finite piecewise linear models. The surface can be closed or have any number of boundary circles. Surfaces with boundary may be nonorientable, and their boundaries are free to move.

[Theorem 17.1](surface-isotopy/source/chapter17.tex#L181) treats both questions for images and for parametrized embeddings. For images the algorithm may choose which points correspond at the end. For parametrized embeddings that correspondence is prescribed. In either case [ordinary and ambient isotopy have the same possible endpoints](surface-isotopy/source/chapter00.tex#L57), even when intermediate embeddings in an ordinary isotopy may be wild.

### Why matching the two sides is hard

The closed case in $\mathbb{R}^3$ addresses [Problem 3.32 in *K3: A New Problem List in Low-Dimensional Topology*](https://math.berkeley.edu/sites/default/files/surv-295-ruberman-watermarked-author-pdf.pdf#page=154). Marc Lackenby highlights a difficulty that remains after cutting along each surface and finding homeomorphisms between the corresponding pieces. The two homeomorphisms can disagree on the surface, and each piece may admit infinitely many mapping classes.

The [matching criterion](surface-isotopy/source/chapter00.tex#L79) asks whether **one surface map extends over both sides**. In three-space the pieces containing infinity must correspond. In the three-sphere either matching of sides is allowed. The algorithm keeps families of possible maps together, records twist powers as integer variables and reduces the remaining extension questions to ones on simpler surfaces. When both sides compress, the key step uses the proposed [relative Heegaard splitting theorem](surface-isotopy/source/chapter00.tex#L318). It must both list the splitting classes up to a genus bound and recognize the class of a given splitting.

### What changes when the surface has boundary?

Cutting along a connected surface with boundary gives a single piece. Its boundary records both local sides of the surface, joined along the boundary circles. The [extension test](surface-isotopy/source/chapter00.tex#L130) asks whether the map induced by a single surface homeomorphism on this entire boundary extends over the piece. For example, an annulus and a Möbius band both give a torus as the cut boundary. The annulus leaves two seams on the torus and the Möbius band leaves one. A [worked example with twisted annuli](surface-isotopy/source/chapter00.tex#L286) shows why allowing an extra twist at a seam can give a false positive.

### Algorithm, proof and algebraic invariants

| Topic | Where to start |
| --- | --- |
| Decision procedure | [§17.1](surface-isotopy/source/chapter17.tex#L5) gives the algorithm for both kinds of surface. [§§17.3–17.4](surface-isotopy/source/chapter17.tex#L155) give the termination and correctness arguments. |
| Boundary maps | [Chapter 1](surface-isotopy/source/chapter01.tex) treats extension over a piece. [Chapter 2](surface-isotopy/source/chapter02.tex) imposes the constraints from all pieces simultaneously. |
| Relative splittings | [Chapter 5](surface-isotopy/source/chapter05.tex) explains how splitting classes determine boundary actions. The two recognition arguments culminate in [Chapter 12](surface-isotopy/source/chapter12.tex) and [Chapter 16](surface-isotopy/source/chapter16.tex). |
| Complete invariants | [§0.6](surface-isotopy/source/chapter00.tex#L191) explains the fundamental group diagram of Bellettini, Paolini and Wang for closed surfaces and gives a marked inclusion for surfaces with boundary. [§17.5](surface-isotopy/source/chapter17.tex#L213) treats comparison of algebraic data known to come from embeddings. |

## Extension to links of surfaces

The [four companion papers](surface-links/) extend the connected-surface problem to a finite disjoint union of surfaces, possibly linked or nested. A single motion must keep all components disjoint at every instant. In the [three-band example](surface-links/source/03-simultaneous-isotopy.tex#L36), every pair can be separated, but the triple cannot.

Each component can have a prescribed endpoint map or be left free, allowing the algorithm to choose that map. The papers cover both kinds of isotopy in both ambient spaces.

| Scope | Manuscript | Main result |
| --- | --- | --- |
| All maps prescribed | [I · Prescribed maps of surface links](surface-links/papers/01-prescribed-maps.pdf) | Cut along the whole link and decide simultaneous extension across the complementary regions. |
| Free components limited to spheres, tori, disks, annuli, Möbius bands and pairs of pants | [II · Torus equations for surface links](surface-links/papers/02-torus-equations.pdf) | A finite list of boundary maps suffices. The paper also computes all compatible matrices for torus gluings along a forest. |
| Arbitrary genus and any mixture of free and prescribed maps | [III · Simultaneous isotopy of surface links](surface-links/papers/03-simultaneous-isotopy.pdf) | Reduce the problem to simultaneous boundary equations and apply the algorithm developed for connected surfaces. |
| Algebraic classification | [IV · A complete group invariant for surface links](surface-links/papers/04-marked-diagrams.pdf) | Use one group per complementary region and record how the groups of the cut boundaries enter it. |

### Proof status and editions

The connected-surface proof and its extension in Paper III rely on the relative splitting argument. The prescribed-map test, the special cases in Paper II and the completeness proof for the invariant in Paper IV are independent of that argument. The [proof guide](surface-links/CHECKS.md) traces these dependencies and explains the [finite example checks](surface-links/check_examples.py). The five isotopy manuscripts provide mathematical algorithms and pseudocode. The repository contains no full implementation or Lean formalization of the isotopy algorithms.

The [unified paper](../collections/surface-isotopy/) uses one set of references and continuous page numbers. The [earlier collection (PDF, 313 pages)](../collections/surface-links/Links-of-Surfaces.pdf) keeps the five original manuscripts and their numbering. In that edition the connected-surface manuscript begins on PDF page 61. See the [original contents and build instructions](../collections/surface-links/) for page ranges and sources.

## Degree-one maps that increase Heegaard genus

**[Read the preprint (PDF, 11 pages)](degree-one-maps/degree-one.pdf)** · [Reading guide](degree-one-maps/) · [LaTeX source](degree-one-maps/source/degree-one.tex) · [Lean project](../lean/kirby-3-33/)

[Problem 3.33 in *K3*](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf#page=155) asks whether a degree-one map from $M$ to $N$ forces the Heegaard genus of $M$ to be at least that of $N$. The paper proposes a counterexample using a manifold whose fundamental group has rank two and whose Heegaard genus is three.

For four copies joined by connected sum, the target has genus 12. The construction gives a source of genus at most 11 by [joining punctured splittings](degree-one-maps/source/degree-one.tex#L408) and [extending the map across one ball](degree-one-maps/source/degree-one.tex#L524). With more copies the increase is unbounded. These examples have reducible targets. The case of an irreducible target remains outside the scope of the argument.

The [limit theorem](degree-one-maps/source/degree-one.tex#L590) identifies the least source genus per summand in the limit with the rank of the summand’s fundamental group. The [Lean statements](../lean/kirby-3-33/Kirby333.lean) cover repeated sums and depend on [explicit external hypotheses](../lean/kirby-3-33/INPUTS.md), including the geometric constructions described in the paper.
