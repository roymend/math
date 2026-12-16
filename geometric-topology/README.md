# Geometric topology

[Mathematics](../) · **[Read all five manuscripts in one PDF](../collections/surface-links/Links-of-Surfaces.pdf)** · [Contents and page ranges](../collections/surface-links/) · [Proof guide](surface-links/CHECKS.md)

Two annuli can each look like an untwisted band around a circle. One pair may be separated, while the cores of another form a Hopf link. With three bands, even knowing all three pairs can be insufficient. The [rectangular example in Paper III](surface-links/source/03-simultaneous-isotopy.tex#L36) gives explicit coordinates and computes the obstruction.

These papers ask whether one motion can carry **every component at the same time** to its assigned target. The surfaces are compact, tame and pairwise disjoint in $\mathbb R^3$ or $S^3$. A surface link here has dimension two in dimension three. Components can have boundary, and those with boundary can be nonorientable.

## Which paper should I read?

| Question | Manuscript | Main result |
| --- | --- | --- |
| I know where every point should go. | [I · Prescribed maps of surface links](surface-links/papers/01-prescribed-maps.pdf) | Cut along the whole link and decide simultaneous extension across the complementary regions. |
| My free components are spheres, tori, disks, annuli, Möbius bands or pairs of pants. | [II · Torus equations for surface links](surface-links/papers/02-torus-equations.pdf) | A finite list suffices. The paper also computes all compatible matrices for torus gluings along a forest. |
| Some or all of the point correspondences are free, in arbitrary genus. | [III · Simultaneous isotopy of surface links](surface-links/papers/03-simultaneous-isotopy.pdf) | Reduce the problem to simultaneous boundary equations and use the configuration calculation in the connected manuscript. |
| What algebraic data determine the link? | [IV · A complete group invariant for surface links](surface-links/papers/04-marked-diagrams.pdf) | Use one group per complementary region and record how the groups of the cut boundaries enter it. |
| Where is the relative splitting argument proved? | [MS · Isotopy of connected surfaces in three-space and the three-sphere](surface-isotopy/isotopy.pdf) | The connected problem leads to equations with several unknown maps. Chapters 1–17 develop and apply that calculation. |

## Scope and proof status

The algorithms take finite piecewise linear models. They compare images, parametrized embeddings or mixtures of free and prescribed endpoint maps. The boundary may move during the motion. Under these conventions, ordinary isotopy through embeddings of the whole union and ambient isotopy give the same endpoint test. An ambient motion can follow a different path. The region of infinity matters in three-space.

These are AI-assisted research manuscripts open for review. The unrestricted decision theorem in III uses the [relative splitting assertion](surface-isotopy/source/chapter00.tex#L318) and its proof in MS. The reduction to simultaneous equations, the procedures of I and II and the classification theorem of IV do not use that assertion. The [proof guide](surface-links/CHECKS.md) identifies the dependencies and the scope of the computational checks. The topology projects provide mathematical algorithms, LaTeX and figures. They do not include a full implementation or a Lean formalization.

- [Surface links](surface-links/) has the four papers, their [sources](surface-links/source/) and [finite example checks](surface-links/check_examples.py).
- [Connected surfaces](surface-isotopy/) has the earlier manuscript, [chapter sources](surface-isotopy/source/) and [bibliography](surface-isotopy/source/references.tex).
- [Collected edition](../collections/surface-links/) explains how to assemble the five works with a linked reading guide.
