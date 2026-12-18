# External inputs and their mathematical interpretation

## Scope of the dependency check

The symbols below refer to namespace `Kirby333`. The files are ordinary Lean source. Each external mathematical statement occurs as an argument or a field of an argument. The inventory distinguishes named results from applications of textbook theory. **The PL chart descriptions are mathematical reductions supplied as hypotheses.** They are more detailed than a citation to an individual published theorem. A reader checking the geometry should review the reductions here, especially the choices of markings and the two boundary orientations.

| Public theorem | Geometric inputs | Other inputs |
| --- | --- | --- |
| `counterexample` | `GeometricInputs` | `Sums`, `BZ` |
| `stable_genus` | `GeometricInputs` | `Sums`, `LowerInputs`, a manifold and a sequence of repeated sums |
| `upper` | `Inputs D` for a specified `D` | a sequence of repeated sums, a positive index at least two |

`GeometricInputs` means that there exists a single `Geometry` satisfying `Inputs`. This is the main outstanding instantiation. The logical axiom check says nothing about the truth of that proposition. No input asserts a strict genus increase, the existence of low-genus degree-one sources, or the asymptotic formula.

## 1. Conventions that connect the definitions to topology

[Spaces.lean](Kirby333/Spaces.lean) uses small Hausdorff, compact, path-connected spaces with charts modeled on Euclidean three-space. There is a basepoint, finite generation of its fundamental group, and an additive isomorphism from the integers to third integral singular homology, the latter packaged as an existence statement. The group uses Mathlib's fundamental groupoid and the homology uses its singular homology functor with coefficients in the integer module.

These are the standard closed connected orientable three-manifolds with harmless auxiliary choices. Compactness gives a finite atlas and second countability. Connected manifolds are path connected. Top homology detects orientability by Hatcher, *Algebraic Topology*, Theorem 3.26. Finite generation follows from a finite triangulation or a Heegaard splitting. For the PL convention see Moise, *Affine structures in 3-manifolds. V. The triangulation theorem and Hauptvermutung*, Ann. of Math. 56 (1952), 96–114, and [Calegari, Notes on 3-manifolds, pp. 1–2](https://sschleimer.warwick.ac.uk/Teach/2018_3MFDS/References/Calegaris_notes.pdf#page=2). PL coordinates can be transported to the round sphere, ball and planar models used here.

The existential choices of generators in `DegreeOne` allow independent orientations. Equivalently, one can choose the source orientation so the degree is positive. This is appropriate for [K3, Problem 3.33](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf#page=155). A single oriented counterexample suffices even when orientations are included in the data. Likewise, changing the orientation of the source does not affect genus or the minimum. The theorem does not prescribe orientations of an already fixed map.

`Handle g` is a rectangular disk minus the interiors of $g$ separated disks, times a closed interval. Cutting the planar surface along disjoint arcs to the outer boundary and thickening gives a ball with $g$ one-handles. In `Split`, two copies embed by continuous injections, their images cover, and their interiors are disjoint. Compactness and Hausdorffness give embeddings. Invariance of domain identifies intrinsic and ambient interiors, applied also to the inverse on an open subset of the image. Each boundary point lies in the other closed image by the cover property, and cannot be in its interior by density of the first interior. Thus the two boundaries coincide. The quotient is the usual Heegaard gluing. The same reasoning applies to `IsSum`, where the deleted balls lie in larger charts. The definition permits either gluing sign. Each subsequent summand may be oriented to match. These interpretations of the definitions are explained here at the mathematical level.

## 2. Numerical hypotheses

All of the following are in [Spaces.lean](Kirby333/Spaces.lean) and [Rank.lean](Kirby333/Rank.lean).

- **`BZ`** supplies a closed manifold of group rank two and Heegaard genus three. See Boileau and Zieschang, [Heegaard genus of closed orientable Seifert 3-manifolds](https://doi.org/10.1007/BF01388469), Invent. Math. 76 (1984), 455–468. The two numerical values appear together in [Piergallini, Covering homotopy 3-spheres, end of §2](https://mat.unicam.it/piergallini/home/papers/hspheres.pdf#page=5).
- **`Sums.exist`** is existence of iterated connected sums. Remove chart balls and identify their boundaries using collars. Iterate from index one. The unused zeroth term may be arbitrary.
- **`Sums.add`** is additivity of Heegaard genus for the connected sum. See [Bachman, Schleimer and Sedgwick, Sweepouts of amalgamated 3-manifolds, p. 171](https://msp.org/agt/2006/6-1/agt-v6-n1-p06-p.pdf#page=1) and the classical sources cited there.
- **`Sums.vanKampen`** identifies the fundamental group of a sum with the free product, represented by Mathlib's `Monoid.Coprod` on groups. Apply [Hatcher, Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 1.20, to the collared seam and to filling each puncture. The sphere is simply connected. Any change of basepoint gives an isomorphism.
- **`LowerInputs.grushko`** supplies the lower inequality for the rank of an abstract free product of finitely generated groups. See Grushko, *On the bases of a free product of groups*, Mat. Sb. (N.S.) 8 (1940), 169–182, or [Calegari, proof following Stallings, p. 13](https://sschleimer.warwick.ac.uk/Teach/2018_3MFDS/References/Calegaris_notes.pdf#page=13). The opposite inequality is `rank_sum_le`, proved by induction on the free product.
- **`LowerInputs.splits`** is existence of a splitting, [Calegari, Proposition 3.22](https://sschleimer.warwick.ac.uk/Teach/2018_3MFDS/References/Calegaris_notes.pdf#page=23). **`generators_of_split`** gives a surjection from the free group of the displayed genus. Include the first handlebody and attach only two- and three-handles. Lean derives the rank bound from the surjection and proves the minimum is attained.
- **`LowerInputs.covers`** gives the existence of a surjective group homomorphism for a degree-one map. See [Hatcher, §3.3, Exercise 10](https://pi.math.cornell.edu/~Hatcher/AT/ATch3.pdf#page=74) and Proposition 3.29. Lift to the cover corresponding to the image of the induced map. An infinite-sheeted cover has zero top homology. A finite-sheeted cover has degree the number of sheets, which divides one. Transport the basepoint after applying the induced map.

The example does not use `LowerInputs`. The limiting theorem does not use `BZ`. The `Sums` record is shared, although only its van Kampen field is used in the estimates for a supplied sequence.

## 3. What the geometric parameters mean

`Geometry` extends `PL`, `Charts`, `Atlas` and `Models`. These structures specify data and predicates. They have no global instances. Use a single consistent choice of the following interpretations.

| Parameter | Intended meaning |
| --- | --- |
| `origin`, `inside`, `reverse` | An interior basepoint in the handlebody, its interior, and the class of orientation-reversing PL self-homeomorphisms. |
| `sheet`, `haus`, `middle` | The Hausdorff boundary surface of the model handlebody, and the compact intervening space with its two end parametrizations after all holes are filled. |
| `good` | The inclusion of a compact connected PL manifold obtained by deleting disjoint ball interiors from its indicated closed filling. The indicated spheres parametrize the entire oriented boundary, coherently for some orientation. |
| `framed` | Such a body with two disjoint parametrized caps in the interior. The caps respect the same orientation. The intervening space is the complement of the open caps in the filling. `Atlas.standard` additionally requires an actual product homeomorphism. |
| `summand` | A punctured split manifold with a marked point inside the left cap, an attaching point on the splitting surface and a puncture in the open collar clear of the attaching disk and the middle level surface. |
| `auxiliary` | A closed split manifold with its two handlebody coordinates meeting at the selected boundary basepoint. The two parametrizations need not induce the same orientation. |
| `neat` | A family of pairwise disjoint proper PL arcs with the indicated distinct endpoints. |
| `oriented` | A compact oriented three-manifold with the entire boundary given by the listed sphere coordinates, all bearing the boundary orientation. |

An orientation on a body is tracked by its boundary coordinates and the cap conventions. The closed spaces by themselves record orientability. The predicates above are opaque. The reader must check that the chart and gluing facts below refer to these same choices. In particular, verifying the Lean implications does not verify that these predicates have been realized by a PL library.

## 4. Handlebody facts

[Matching.lean](Kirby333/Matching.lean) uses three fields of `HandleFacts`.

1. `realize` asks for a reversing PL realization of an automorphism of the **based** fundamental group, fixing the chosen interior point. [Hensel, A primer on handlebody groups, Theorem 6.3](https://www.math.lmu.de/~hensel/papers/hno4.pdf#page=21) supplies an orientation-preserving outer realization. For genus zero the group is trivial. For genus one inversion is realized by reversing both factors of the solid torus. In every genus reflection of the interval factor in the thickened planar model reverses orientation and induces the trivial outer class. Move the image of the basepoint back by an interior isotopy. The remaining discrepancy is inner. Moving the basepoint around an interior loop by ambient isotopy and taking the final map realizes conjugation, with the inverse loop available for the other convention. For this last assertion subdivide the loop into paths in coordinate balls, move the point by ball-supported PL isotopies, and use the track of the basepoint in the induced homotopy. These adjustments to the cited theorem are part of the geometric input.
2. `graph` realizes a based homomorphism from a handlebody to the group of the target by a map avoiding a specified point, with prescribed transport to the global basepoint. Deleting a point induces an isomorphism by van Kampen. Transport back first, lift the loop classes through that isomorphism and use the edges of a rose spine. A basepoint on the boundary can be included by a whisker to the spine. The handlebody has the based homotopy type of this graph.
3. `classify` uses the same isomorphism and the classification of maps from a graph. If the transported maps on fundamental groups agree, the basepoint paths yield a path between the two vertex images, replaceable by a path in the punctured target in its relative class. Move the vertex along that path. On each edge, equality of the transported classes gives a filling of the boundary of the edge times an interval. This yields the required homotopy in the punctured target. No asphericity assumption is involved.

For graph spines see [Calegari, pp. 22–23](https://sschleimer.warwick.ac.uk/Teach/2018_3MFDS/References/Calegaris_notes.pdf#page=22) and for transport and graphs see Hatcher, §§1.1 and 1.A. The external facts involve individual homomorphisms or equality of homomorphisms. The construction of the automorphism matching two generating tuples is in Lean.

## 5. Elementary PL descriptions used by the construction

The following are applications of the definitions of Heegaard splitting, connected sum, PL collars, and van Kampen. They are **not quoted as individual published theorems**. The explanations specify the geometry still outside Lean. See [Calegari, Definition 3.21 and Proposition 3.22](https://sschleimer.warwick.ac.uk/Teach/2018_3MFDS/References/Calegaris_notes.pdf#page=23), Hatcher, Theorem 1.20, and [Bryant, Piecewise Linear Topology, §§3 and 6](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/pltop.pdf).

### 5.1. Display of the target

`DisplayFacts` in [Results.lean](Kirby333/Results.lean) supplies the central punctured three-sphere and the inclusions of the marked punctured summands. In the standard connected sum put the punctured copies around a sphere with $k$ disjoint ball interiors removed. Equivalently join the summands along a tree and collect the connecting collars into the central sphere with holes. The usual independence of chart balls and associativity of connected sum identify this model with any of the terms in `Powers`. Choose gluing signs to agree with that term. Choose one minimum splitting per copy, place the punctures in the specified collars, and keep the attaching disks separate. The special point lies in the first left cap.

A small open enlargement of the central region by collars gives `Window`. It avoids that point and retracts onto the central region. Filling the boundary spheres by balls gives the three-sphere without changing the fundamental group, so the region is simply connected. For the boundary sum use the orientation **opposite** to its orientation in the target. The face parametrizations then agree with the boundary orientations of the punctured summands. The data include no vanishing homology assertion for the new outer sphere.

### 5.2. Double and split connected-sum charts

`SumCharts` in [Pinching.lean](Kirby333/Pinching.lean) has three fields.

- `doubles` supplies the double of a genus $m$ handlebody with the two parametrized copies covering it. Where their images agree, the parameters agree, by identity gluing. Lean pastes the identity maps to obtain the fold.
- `free` is freeness of rank $m$ for the fundamental group at any point, by the graph spine and Hatcher, Proposition 1A.2.
- `charts` gives a `SumChart` for a marked punctured splitting and any marked auxiliary splitting. Use balls centered on the splitting surfaces, with equatorial disks, and match hemispheres by a reversing sphere identification. The two halves are boundary connected sums. Cutting along the separating disk recovers the shaved halves. Joining the zero-handles across this disk keeps the one-handles on the two sides, giving genus $m+h$. The unchanged puncture is in the intervening product. Choose the shortening collars thin enough to preserve the marked chart, and the collars along the new sphere compatible with its equator.

Here are the details behind the fields of `SumChart` and `Shaved`.

1. The two sides of the summing sphere are closed embedded sets covering the source. Hence their disjoint union maps by a quotient map. Collapse the boundary of each side at this sphere in radial coordinates. A closed collar with its end crushed is a ball. This gives `a` and `b`, constant on their common sphere with the two attaching values. Nothing moves at the old puncture or in a small open chart around the marked point. The entire inverse image of that point is unchanged. The coordinate function on this chart can be assigned arbitrary values elsewhere.
2. In each shortened cap the summing disk cuts off a shaved part of the auxiliary handlebody. Use a basepoint in that disk as the cap origin. It goes to the boundary basepoint of the restored auxiliary handlebody. The same collar coordinates give the equalities `left` and `right`. Removing a boundary half-ball and shortening a collar preserve the fundamental group. Crushing the separating disk also induces an isomorphism on that side, by contractibility and the subcomplex property. This gives `Shaved.iso`.
3. The separating disk is simply connected. Van Kampen makes this shaved half a free factor with free complementary factor of rank $h$. Thus any basis extends, the assertion `Shaved.extendBasis`. When the old puncture lies on the other side of a full half, filling it induces an isomorphism, and the cap-to-filled-half inclusion is a collar equivalence. These choices can be made separately on the two caps.

Lean checks how these squares induce the correct first $m$ images after folding. In particular `PinchFacts` is **proved** by `pinching` from `SumCharts`. It is not an additional external premise of the public theorems.

### 5.3. Caps and one seam

`CollarFacts` in [Assembly.lean](Kirby333/Assembly.lean) uses the following facts.

- `body`, `leftInj`, `rightDisjoint` and `capOpen` express the inclusion, disjointness, and interior chart properties of the two caps.
- `split` says that a filled space with two caps and an intervening product has a splitting of the displayed genus. Absorb half of the product as a boundary collar on each cap. The resulting two embedded handlebodies meet along the middle level.
- `splice` gives the underlying cut-and-paste space for **one** pair of caps. Delete their interiors and insert a boundary cylinder. A reversing identification makes the retained orientations agree with the glued orientation. The two retained sides are disjoint and the ends of the new cylinder are exactly the two attaching surfaces. Closed PL pieces covering a compact Hausdorff space give the quotient descriptions in `Seam`. After the holes are filled, the middle is described by two successive `Join` diagrams with an inserted product. No map to the target is part of this field.

[Product.lean](Kirby333/Product.lean) proves that the concatenated middle is a product. It rescales the two intervals, compensates for the seam homeomorphism on the second surface coordinate, and proves the pasted map is a continuous bijection from a compact space to a Hausdorff one. [Pasting.lean](Kirby333/Pasting.lean) proves the general descent lemma. Lean uses it to construct the map on the inserted seam and proves the boundary and unique-sheet assertions inductively.

## 6. Punctures, arcs and the final ball

The subfields of `FillingFacts` are in [Paths](Kirby333/Paths.lean), [Arcs](Kirby333/Arcs.lean), [Tube](Kirby333/Tube.lean) and [Filling](Kirby333/Filling.lean).

1. **`puncture`** is injectivity on the fundamental group when a point complement is included in a three-manifold. This is the injective part of the isomorphism from van Kampen at a coordinate ball. The source surjectivity argument itself is `still_onto`. It uses the last surviving right cap and takes place before any arc choices.
2. **`ArcFacts.haus`, `endpoints`, `connected`** supply Hausdorffness of the punctured manifold, two different points on the model two-sphere, and path connectedness after deleting one more point. A path through a small ball or boundary half-ball can be rerouted off its center. The selected point in the application is interior.
3. **`ArcFacts.generalPosition`** realizes a finite collection of relative path classes by disjoint proper PL arcs. The source of the map is a disjoint union of intervals. Use a collar to give the arcs separate short end segments, push the remaining paths into the interior and use relative general position there. In dimension three the double-point dimension bound is $2-3<0$. See [Bryant, Theorem 4.3 and Corollary 4.4, p. 17](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/pltop.pdf#page=17). The marked point is already excluded. The lemma `prescribe` obtains the required path classes in Lean by inserting a loop at a single common basepoint.
4. **`ArcFacts.hep`** is the relative homotopy extension property, [Hatcher, Proposition 0.16](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf). Remove a small ball about the protected point, disjoint from the arcs. Triangulate with the arcs, old boundary and new boundary as a subcomplex. Use the given relative path homotopies on the arcs and constant homotopies on all boundary components. Extend on the complement of the ball and retain the original map inside the punctured ball. The field works for any target. Lean applies it to the point complement and proves continuity after restoring the protected point.
5. **`TubeFacts`** gives the regular neighborhood of the filled balls and a chain of arcs. This is a geometric application of [Bryant, §§3–4, especially Theorem 3.16 and Corollary 3.17](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/pltop.pdf#page=13). Add thin collars to the old balls and disjoint product tubes along the proper arcs. Starting at the first ball, each tube joins the current ball to the next separate ball along disks. Such a boundary connected sum of two balls is a ball. Equivalently, choose a collapsible thickening of the chain. No cycle is created. The result is intrinsic and does not require unknotted arcs. The portion outside the old open balls can be taken in any given open neighborhood of the arcs and the boundary. Its outside face is parametrized by the boundary of the new ball, and its remaining faces have precisely the original punctured-manifold orientations. The exterior contains a neighborhood of the protected point. The two closed pieces intersect in the displayed outside face, giving the quotient and seam conditions. There are no maps to the target in this input.
6. **`HomologyFacts.sphere`** is the integral homology calculation $H_2(S^2)\cong\mathbb Z$, Hatcher, Corollary 2.14. **`boundary`** says that for any continuous map of a compact oriented region with its full boundary given by coherently oriented spheres, the sum of their pushed-forward classes is zero. The connecting homomorphism takes the relative fundamental class to the oriented boundary class. Exactness of the pair kills its image in the region. Now use functoriality. See Hatcher, §§2.1 and 3.3, including the discussion of fundamental classes for manifolds with boundary before Theorem 3.43. Changing the generator of the model sphere reverses every sign simultaneously.
7. **`HomologyFacts.hurewicz`** is the nullhomotopy consequence of Hatcher, Theorem 4.32 in degree two, for a simply connected target. The Hurewicz image is the pushforward of a generator. The proof in `cancel` applies the preceding boundary formula once to the central region and once to the shell. It isolates the outside term and invokes Hurewicz in the open simply connected neighborhood. [Cone.lean](Kirby333/Cone.lean) constructs the extension over the ball from that nullhomotopy.
8. **`LocalDegree`** is the local degree formula for an isolated single sheet. Invariance of domain makes the injective restriction to the open set a homeomorphism onto its open image. Excision identifies the map on local top homology with the resulting isomorphism. Naturality and Hatcher's Theorem 3.26 show that the map of fundamental classes is multiplication by a sign. Orient the source to give the positive sign. See Hatcher, Theorem 2.20, §§2.B and 3.3. Lean proves uniqueness of the inverse image and injectivity on an open neighborhood for the particular map to which this test is applied.

## 7. How to inspect the boundary of the formalization

In a Lean file importing `Kirby333`, try the following commands.

```lean
#print Kirby333.GeometricInputs
#print Kirby333.Inputs
#print Kirby333.SumCharts
#print Kirby333.SumChart
#print Kirby333.CollarFacts
#print Kirby333.DisplayFacts
#print Kirby333.FillingFacts
#print Kirby333.TubeFacts
#print Kirby333.Sums
#print Kirby333.LowerInputs
#print Kirby333.counterexample
#print Kirby333.stable_genus
```

The principal work required to turn these conditional results into closed theorems is to build the PL interpretation and prove its laws, connect the named external results to those concrete definitions and provide their Lean proofs. The verification log isolates what was checked in this project.
