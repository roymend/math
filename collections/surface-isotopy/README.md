# Deciding isotopy of surfaces and surface links in three-space and the three-sphere

**[Read the paper (PDF, 304 pages)](surface-isotopy.pdf)** · [Download the standalone source ZIP](surface-isotopy-source.zip) · [Browse the LaTeX](source/) · [Mathematics](../../) · [Geometric topology](../../geometric-topology/)

Given two embeddings of a compact surface, can a motion of the surrounding space carry one onto the other? Even if the corresponding pieces obtained by cutting are homeomorphic, the homeomorphisms may disagree on their shared boundary. The paper proposes an algorithm to decide whether a compatible choice exists, including when the pieces admit infinitely many boundary actions.

The main case addresses [Problem 3.32 of *K3*](https://math.berkeley.edu/sites/default/files/surv-295-ruberman-watermarked-author-pdf.pdf#page=154). The input consists of finite PL models of tame embeddings in three-space or the three-sphere. The surface may have arbitrary genus and any number of boundary circles. Bordered components may be nonorientable. Both ordinary and ambient isotopy are considered. We can ask about images alone or specify the final correspondence of points. In the extension to links, the entire union must remain embedded throughout the motion.

## Five results in one argument

The [introduction](source/opening.tex) gives the statements on pp. 2–3, explains the methods on pp. 3–5 and maps the proof dependencies on p. 6. Printed and PDF page numbers agree.

| Result | What it gives | Where to read |
| --- | --- | --- |
| A · Connected surfaces | A uniform procedure for the four endpoint questions in either ambient space | [Algorithm and proof](source/chapter17.tex), pp. 247–254. Theorem 17.1 is on p. 252. |
| B · Prescribed maps | Test a given correspondence on any finite link, keeping the old boundaries through sphere decomposition | [Chapter 18](source/chapter18.tex), pp. 255–264. The algorithm starts on p. 262. |
| C · Finite choices and torus gluings | Compute all compatible cut-boundary classes for six types of free component. A second calculation gives lattice families of matrices for torus gluings along forests. | [Chapter 19](source/chapter19.tex), pp. 265–275. See Theorems 19.1 and 19.6. |
| D · Simultaneous isotopy | Allow arbitrary genus, linking, nesting and mixtures of prescribed and free maps | [Chapter 20](source/chapter20.tex), pp. 276–290. See the three-band obstruction on p. 277 and `CompareLinks` on p. 287. |
| E · Marked group diagram | Classify mixed links by one group per region, peripheral maps, intersection forms, sheet actions and incidence data | [Chapter 21](source/chapter21.tex), pp. 291–300. The classification proof begins on p. 298. Deciding isomorphism assumes realizable data. |

The six free types in Theorem C are spheres, tori, disks, annuli, Möbius bands and pairs of pants. The torus gluing calculation fixes the decomposition and the maps on unpaired boundaries.

## Reviewing the proof

The general free-map decisions in A and D rely on the relative splitting assertion in [§0.8](source/chapter00.tex). The key point is to recognize a given splitting in a finite list. Merely producing a list that meets every class would leave possible repetitions unresolved.

1. [§2.1](source/chapter02.tex) specifies the simultaneous boundary problem. First use its incompressible case, which requires no splitting recognition. [Chapter 5](source/chapter05.tex) explains how recognition supplies the additional boundary actions in the compressible case.
2. [§3.5](source/chapter03.tex) connects presentations. [Chapter 4](source/chapter04.tex) tracks the markings. [§6.2](source/chapter06.tex) gives the order of the induction on ambient manifolds.
3. Check the agreement of different readings of a presentation, including auxiliary vertices, in [§§12.5–12.6](source/chapter12.tex) and [§§16.6–16.8](source/chapter16.tex). The recognition conclusions are Propositions 12.2 and 16.2, pp. 192 and 246.
4. [§17.4](source/chapter17.tex) completes the simultaneous calculation before specializing to one surface. [§§20.5–20.12](source/chapter20.tex) show how all the link equations fit that calculation. Each seam starts with zero additional twist.
5. B, C, the reduction in D and completeness in E have proofs independent of the relative splitting assertion. The geometric decision enters the diagram comparison in Corollary 21.8.

This is a research preprint for independent review. The proofs and pseudocode are mathematical arguments. There is no complete software implementation or formal verification of the isotopy algorithm. The manuscript describes the use of OpenAI Codex on p. 6.

## Building and checking the files

The [source ZIP](surface-isotopy-source.zip) contains one top-level document, [main.tex](source/main.tex), its TeX inputs and fifteen vector figures. Extract it and run the following command three times in the extracted directory to resolve the contents and cross-references.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
```

To regenerate the archive and PDF from the tracked sources, run these commands in this directory with Python 3.10+ and pdfLaTeX on the path. Omit the output option to replace the two files in this directory.

```sh
python -m pip install PyMuPDF==1.25.3
python build.py --output rebuilt
```

The [builder](build.py) extracts the new archive into a temporary folder, compiles it there, renders every page and checks statement destinations, bibliography keys, bookmarks, internal links and page bounds. The checked TeX Live 2026 build has 87 numbered statements, 59 bibliography entries and 185 bookmarks. These are document checks.

For finite examples, run the two standard-library scripts separately.

```sh
python check_local_models.py
python ../../geometric-topology/surface-links/check_examples.py
```

The [local checks](check_local_models.py) compare resolutions and cuts through two events (§14.4), test incidences at the exceptional diagonal (§9.4) and trace cyclic strips and tilted triples (§15.6). The [link checks](../../geometric-topology/surface-links/check_examples.py) exercise matrices, the three bands, path decompositions and boundary partitions. The [original test guide](../../geometric-topology/surface-links/CHECKS.md) uses the earlier numbering. Finite checks cannot establish the geometric reductions or the coverage and uniqueness arguments for all splittings.

## Earlier editions

The [connected manuscript](../../geometric-topology/surface-isotopy/) and [four link papers](../../geometric-topology/surface-links/) remain available. In the unified paper the connected argument retains its original chapter numbers 0–17. The four papers I–IV correspond to Chapters 18–21, with new statement numbers. The [313-page collected edition](../surface-links/) preserves their earlier pagination and individual bibliographies.
