# Proof guide and checks

[Links of surfaces](./) · [Collected PDF](../../collections/surface-links/Links-of-Surfaces.pdf) · [Connected manuscript](../surface-isotopy/)

This page identifies which statements the four arguments need and how to reproduce the finite checks. It is a guide to reviewing the proofs. The mathematical manuscripts have no independent referee report or formal verification attached.

## What depends on what?

| Conclusion | Proof | Uses the relative splitting argument in MS? |
| --- | --- | --- |
| Prescribed endpoint decision | [I, Theorem 1.1](source/01-prescribed-maps.tex#L180) | No |
| Free spheres, tori, disks, annuli, Möbius bands and pairs of pants, with any other maps prescribed | [II, Theorem 1.1](source/02-torus-equations.tex#L113) | No |
| Matrix families for a forest of torus gluings | [II, Theorem 6.1](source/02-torus-equations.tex#L238) | No |
| Exact reduction for arbitrary genera | [III, Theorem 1.1](source/03-simultaneous-isotopy.tex#L178) | No |
| Unrestricted simultaneous decision | [III, Theorem 1.2](source/03-simultaneous-isotopy.tex#L281) | Yes, through [III, Proposition 9.1](source/03-simultaneous-isotopy.tex#L199) |
| Additional cases with product factors | [III, Corollary 15.1](source/03-simultaneous-isotopy.tex#L327) | No. Uses the lift theorem of IV. |
| Complete invariant for mixed links | [IV, Theorem 1.1](source/04-marked-diagrams.tex#L182) | No |
| Deciding isomorphism of realizable diagrams | [IV, Corollary 10.2](source/04-marked-diagrams.tex#L232) | Only to the extent needed for the corresponding geometric decision |

MS denotes [the earlier manuscript at revision e3af725](https://github.com/roymend/math/tree/e3af725a29b4223dcb37fb88873e04d656ba3dca/geometric-topology/surface-isotopy). Its full text follows Paper IV in the collection. It is part of the proposed general proof. The specific issue to review there is the construction of relative splitting lists **with recognition**, including the two proofs that different descriptions of the same splitting lead to the same answer.

## The general algorithm

Start at [CompareLinks](source/03-simultaneous-isotopy.tex#L266). In the collected edition this is page 43. The following checks explain why the input to the boundary calculation is within its stated scope and which results supply the calculation.

1. **A common motion.** [I, Lemma 2.1](source/01-prescribed-maps.tex#L46) uses Craggs’s theorem on the entire source. Disk and half-disk charts exclude local cut points. A match on separate components could collide during the motion. In three-space move the compactification point only inside its assigned open region, then correct the ambient isotopy to fix it.
2. **One cut and one set of maps.** At each vertex require one extension on all its boundary components. [I, Theorem 4.1](source/01-prescribed-maps.tex#L99) gives both directions by lifting and descending through the cut. A closed component uses the same map on its two sides. A bordered component gives one connected double. The boundary over a disk is a sphere and still has an incidence.
3. **Actual interval bundles.** [III, §§5–8](source/03-simultaneous-isotopy.tex#L109) construct all bundles in disjoint cut collars at once. The signed seam map follows from transport of local orientations. Rescaling a collar pushes the free part of the map into the trimmed surface, even when it contains twists. An independent twist on the intervening annulus would enlarge the set of answers. In the reverse direction attach the original strips and correct the representatives on whole boundary components before descending.
4. **Reducible regions.** [I, Lemma 5.1 and Theorem 6.1](source/01-prescribed-maps.tex#L119) keep each old boundary parametrized through sphere surgery and reassembly. With $n$ surfaces, $c$ closed, the initial $n+c$ boundary components are distributed among $c+1$ pieces. Each reducing cut increases the number of pieces by one and each new piece has old boundary. This gives the bound $n-1$ for $n>0$. [III, Lemma 11.1](source/03-simultaneous-isotopy.tex#L255) cuts the ambient spheres at the same time. Abstract gluings without these embeddings would not suffice.
5. **Simultaneous input.** Compare [III, §4](source/03-simultaneous-isotopy.tex#L92) with [MS, §2.1](../surface-isotopy/source/chapter02.tex#L5). There can be many pieces, many bundles and several horizontal faces at the same piece. Each specified lift is rigid, the initial additional seam powers are constrained to zero and the optional determinant sign can be branched over. The connected endpoint statement by itself would give no test of the joint restrictions.
6. **Order of the calls.** [MS, Proposition 2.1](../surface-isotopy/source/chapter02.tex#L35) is conditional on the splitting calculation. Its incompressible case is proved first and can be used in the internal comparisons. [MS, Proposition 5.1](../surface-isotopy/source/chapter05.tex#L3) derives the required boundary actions from the [relative splitting assertion](../surface-isotopy/source/chapter00.tex#L318). The induction in [MS, §6.2](../surface-isotopy/source/chapter06.tex#L27) uses inherited ambient pieces on smaller calls. The hyperbolic calculation can also shorten the suture list at the same root with the same kernel.
7. **Recognition.** [MS, Lemma 0.10](../surface-isotopy/source/chapter00.tex#L326) requires coverage, preservation of the output, agreement of readings and a check for each auxiliary vertex. Review [connectivity](../surface-isotopy/source/chapter03.tex#L106), the [first graph](../surface-isotopy/source/chapter12.tex#L70) and its [uniqueness proof](../surface-isotopy/source/chapter12.tex#L129), then the [second graph](../surface-isotopy/source/chapter16.tex#L80) and its [system and terminal comparisons](../surface-isotopy/source/chapter16.tex#L101). The conclusions are [Proposition 12.2](../surface-isotopy/source/chapter12.tex#L174) and [Proposition 16.2](../surface-isotopy/source/chapter16.tex#L135). A finite covering list that might have unidentified repetitions would be insufficient.
8. **Termination and recovery.** The first part of the proof in [MS, §17.4](../surface-isotopy/source/chapter17.tex#L179) supplies the relative calculation before specializing to a connected input. The multiset argument in [MS, §2.6](../surface-isotopy/source/chapter02.tex#L145) allows arbitrarily many initial variables. A path of product identifications can keep a maximal weight temporarily. The grouped operation includes the immediate compressions that remove that weight. [III, §§9–12](source/03-simultaneous-isotopy.tex#L195) apply this calculation and prove the final implications. A positive search for an actual PL witness occurs only after existence is known.

## Further checks on the direct proofs

- [I, Proposition 7.1](source/01-prescribed-maps.tex#L154) distinguishes vertices on the **entire** boundary. Each remaining face is a slit disk. This both rules out a clean reducing disk and forces the prescribed map up to isotopy when applying Haken–Matveev recognition.
- [II, §4](source/02-torus-equations.tex#L74) uses the two full sides of an individual torus in the sphere. In the simultaneous cut the adjacent maps can both be injective. The two candidate classes still have to pass the full link test.
- [II, §§8–11](source/02-torus-equations.tex#L169) check the disjointness clause in Baroni’s theorem, keep the two ends of each paired twist tied to one integer, and rule out unanchored cycles using the forest hypothesis. A path with no edges has two endpoint prescriptions at its single vertex.
- [IV, Theorem 4.1](source/04-marked-diagrams.tex#L87) passes from commutation of outer classes to actual commutation by uniqueness of an extremal map. Sphere and torus doubles are treated separately. [III, Proposition 14.1](source/03-simultaneous-isotopy.tex#L312) only uses this result of IV. It does not rely on IV’s later diagram decision.
- [IV, §§5–6](source/04-marked-diagrams.tex#L100) recover the factor partition from relations in second group homology. Normal generation by the boundary images uses the embedding in a sphere. [IV, Lemma 7.1](source/04-marked-diagrams.tex#L153) uses one common group isomorphism per factor, with a separate conjugating element at each boundary. Its proof checks the boundary condition in Waldhausen’s theorem and treats handlebodies by cutting on disks.

## Reproducing the finite checks

From this directory run `python check_examples.py` with Python 3.10 or newer. The [script](check_examples.py) needs only the standard library.

| Calculation | Tested range |
| --- | --- |
| Two slope kernels, two sheet involutions, nested tori and signed framings | 692 determinant-one matrices with entries between $-8$ and $8$, and all pairs of framing parameters in that interval |
| Three bands in Paper III | Exact rational crossings at heights $-2/3, 0, 2/3, 0$ and reduced word $bab^{-1}a^{-1}$. The circular diagram gives $ab^{-1}a^{-1}b$. |
| Paths in Paper II | All 94 unlabelled trees with 2–9 vertices and 11,319 choices of partial pairings of their incident edges |
| Block recovery in Paper IV | All 5,295 partitions of sets of sizes 1–8, using the model relations reduced modulo two |

These tests exercise examples and finite instances. The proofs in the papers handle arbitrary sizes and integral coefficients. The script does not test the relative splitting construction.

## Document checks

See the [build commands](README.md#rebuilding) and [collection builder](../../collections/surface-links/volume.py). The publication checks use Tectonic 0.17.0, Python 3.12, PyMuPDF 1.25.3 and ReportLab 4.4.9. The four articles have 57 pages in total. The collected edition adds the three-page guide and the 253 pages of MS. The builder compares the text and rendering of every page with its source and checks the outline and link targets. These checks concern the documents, independently of the mathematical review.
