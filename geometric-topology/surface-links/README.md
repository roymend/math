# Links of surfaces

The [unified paper on surface isotopy](../../collections/surface-isotopy/) develops the connected algorithm first and incorporates these four results as Chapters 18–21. The links below use the original numbering.

[Mathematics](../../) · [Geometric topology](../) · **[Collected PDF](../../collections/surface-links/Links-of-Surfaces.pdf)** · [Proof guide and checks](CHECKS.md) · [Connected surfaces](../surface-isotopy/)

Can several embedded surfaces in three dimensions reach their targets through a single motion? All components, including their boundaries, must stay disjoint at every time. The components may be linked or nested. The [three-band example](source/03-simultaneous-isotopy.tex#L36) shows why even all the pairwise comparisons can give the wrong answer for the full system.

The four papers treat a **finite disjoint union of compact tame surfaces** in $\mathbb R^3$ or $S^3$, given finite piecewise linear models. Components can be closed or have boundary. Bordered components can be one-sided. We allow any genera, labels and allowed permutations. A prescribed map fixes the final correspondence of points on a component. A free map lets the algorithm choose that correspondence.

## Papers

| | Paper | Main statements and procedures | Source |
| --- | --- | --- | --- |
| I | [Prescribed maps of surface links](papers/01-prescribed-maps.pdf) · 12 pp. | [Simultaneous extension](source/01-prescribed-maps.tex#L99) · [Relative sum theorem](source/01-prescribed-maps.tex#L128) · [PrescribedMatch](source/01-prescribed-maps.tex#L167) | [TeX](source/01-prescribed-maps.tex) |
| II | [Torus equations for surface links](papers/02-torus-equations.pdf) · 14 pp. | [Two slopes](source/02-torus-equations.tex#L83) · [FiniteChoices](source/02-torus-equations.tex#L102) · [TorusEquations](source/02-torus-equations.tex#L227) | [TeX](source/02-torus-equations.tex) |
| III | [Simultaneous isotopy of surface links](papers/03-simultaneous-isotopy.pdf) · 18 pp. | [Reduction](source/03-simultaneous-isotopy.tex#L176) · [Simultaneous solver](source/03-simultaneous-isotopy.tex#L195) · [CompareLinks](source/03-simultaneous-isotopy.tex#L266) | [TeX](source/03-simultaneous-isotopy.tex) |
| IV | [A complete group invariant for surface links](papers/04-marked-diagrams.pdf) · 13 pp. | [Diagram](source/04-marked-diagrams.tex#L36) · [Lift actions](source/04-marked-diagrams.tex#L87) · [Completeness](source/04-marked-diagrams.tex#L182) | [TeX](source/04-marked-diagrams.tex) |

### Two direct decisions

1. **Every map prescribed.** Paper I cuts simultaneously, keeping all the boundary maps at a region together. Reducing spheres split the region into irreducible factors. The paper proves why this preserves precisely the extension question with the given boundary values. A finite graph on each boundary then forces its prescribed map up to isotopy.
2. **Free components from a finite list of types.** Paper II allows spheres, tori, disks, annuli, Möbius bands and pairs of pants to be free. Other components can have arbitrary genus with prescribed maps. A torus has two homology kernels when considered alone in the sphere. After matching sides, at most two matrices remain. Each candidate tuple is tested on the entire link by Paper I. This includes every link whose components all have nonnegative Euler characteristic.

Paper II also gives the [torus equations method](source/02-torus-equations.tex#L125). It computes all compatible matrices on a forest of torus gluings of irreducible pieces that each embed in the sphere. The glued space need not embed there. Shared twist parameters can couple different paths and are solved together over the integers.

### General comparison

Paper III treats any mixture of prescribed and free maps. It realizes the unknowns by actual interval bundles in the ambient sphere. Each boundary circle leaves a prescribed annulus between the horizontal surfaces. A twist in a collar of the original surface remains available. An independent turn across this annulus could change the answer.

Theorem 1.1 gives the reduction to boundary equations. Theorem 1.2 derives the decision result using the simultaneous calculation in the [connected-surface manuscript](../surface-isotopy/), called MS. Its relative splitting proof is part of the argument. Read [the dependency guide](CHECKS.md#the-general-algorithm) alongside the papers. [Sections 13–15](source/03-simultaneous-isotopy.tex#L293) also give ways to separate independent tests and handle some links of arbitrary genus without that splitting calculation.

### Algebraic classification

Paper IV extends the [fundamental tree of Bellettini, Paolini and Wang](https://doi.org/10.1142/S0218216521500449) to mixtures of closed and bordered surfaces. Its group data include the action interchanging the sheets of a bordered double. A single group per region suffices even in the reducible case. The [signed framing calculation](source/04-marked-diagrams.tex#L199) illustrates the role of the allowed changes of marking.

The classification proof is independent of the general algorithm. The [isomorphism decision](source/04-marked-diagrams.tex#L222) for diagrams *promised to come from surface links* uses the relevant geometric decision procedure. No test of arbitrary presentations for realizability is claimed.

### Conventions

- For **ordinary isotopy** the entire union moves through embeddings. Intermediate embeddings may be wild. For **ambient isotopy** the surrounding space moves by homeomorphisms from the identity. [Paper I, Lemma 2.1](source/01-prescribed-maps.tex#L46) proves equivalence of the endpoint tests using Craggs’s theorem. The resulting paths can differ.
- For **three-space**, the region of infinity must match. For **the three-sphere**, the incidence tree has no root. With every component bordered there is just one region.
- Boundary circles may move. A requirement to keep another subset fixed throughout the motion would be a separate problem. The finite input includes all required endpoint markings.

## Rebuilding

The [LaTeX sources](source/) use [layout.tex](source/layout.tex) and the [six included vector figures](source/figures/). From the repository root run

```sh
cd geometric-topology/surface-links/source
tectonic --untrusted 01-prescribed-maps.tex
tectonic --untrusted 02-torus-equations.tex
tectonic --untrusted 03-simultaneous-isotopy.tex
tectonic --untrusted 04-marked-diagrams.tex
```

[Tectonic](https://tectonic-typesetting.github.io/) may download packages on its first run. This creates separate copies in the source directory. To replace the published copies include the option `--outdir ../papers` on each command. The figures only need regeneration when changed. Run `python draw.py` with [ReportLab](https://pypi.org/project/reportlab/) installed. See the [collection builder](../../collections/surface-links/) for the combined PDF.

These AI-assisted mathematical manuscripts are open for review. They include algorithms and pseudocode, with [finite checks](check_examples.py) of examples. No full isotopy software or Lean proof is included.
