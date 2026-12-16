# How the papers were checked

[Collection overview](README.md) · [Concordance](CONCORDANCE.md) · [Lean verification record](../../lean/tensor-frontier/STATUS.md)

This edition pairs 17 manuscripts with the 16 December 2026 verification record. The scope is the results and supporting arguments in that formal development. Related exploratory work without a counterpart in this development is excluded.

## What a match means

The correspondence was reviewed against the printed Lean statements, definitions and proof arguments. The [concordance](CONCORDANCE.md) records 181 groups of statements. They cover **479 theorems and five definitions**. Each entry has one primary location. Other papers can reuse the result. For example, the graph formula in paper I is also used in paper XIV. A group can describe a specialization or an intermediate step in a longer argument.

Each article gives a mathematical proof. Finite families sometimes replace dependent types, and sums, products, coefficient maps and geometric configurations are written in standard notation. The papers combine related cases, use public results directly where cited, and omit implementation details such as coercions. The Lean kernel checks the formal propositions. The translation to prose, the comparison of definitions across works and the claims about earlier questions require separate judgment. An index or a successful document build alone cannot establish those correspondences.

### Points to check in a mathematical review

| Papers | Correspondence and scope |
| --- | --- |
| [I](CONCORDANCE.md#paper-1) | The copied letter appears at both selected legs. Each surviving slice is nonzero. The copying argument uses an infinite field. Border applications start over the algebraic closure. |
| [II](CONCORDANCE.md#paper-2) | The path inequality includes coincident labels. Small odd orders 5 through 13 use the printed sums and their reflections. The spectral and geometric conclusions have separate upper and lower arguments. |
| [III](CONCORDANCE.md#paper-3) | The cone gives a feasible distance table for the geometric optimization. The comparison with the cut semidefinite program makes no claim that the cone has a spectral realization. |
| [IV](CONCORDANCE.md#paper-4) | The order is $2m+1$ and the supremum also runs over the common dimension cap. The upper estimate is uniform in the field. The leading constant and exact three-index value are left open. |
| [V](CONCORDANCE.md#paper-5) and [VI](CONCORDANCE.md#paper-6) | The indicated coefficient projection is taken before Zariski closure. The quantitative clique exponent is strict and the parameter is fixed before the alphabet grows. The two routes to the class separation use different lower bounds. Both are about arithmetic families. |
| [VII](CONCORDANCE.md#paper-7) and [VIII](CONCORDANCE.md#paper-8) | Occurrences, parity and coefficient extraction retain edge multiplicities. The classification of reduced sums uses degree and length restrictions with the stated alternatives on sizes or coefficients. The change of presentation has its own hypotheses. |
| [IX](CONCORDANCE.md#paper-9) and [X](CONCORDANCE.md#paper-10) | The lower argument allows chosen lifts. The upper construction gives unique lifts. Rectangular results distinguish bounds in the sum of the dimensions from bounds on each side. The comparison to the literature specifies a version and an interpretation of the size quantifier. |
| [XI](CONCORDANCE.md#paper-11) | Normalization by the automorphism count, the complement including the isolated rows, empty sides, and the separate counts of gates and wires all matter. |
| [XII](CONCORDANCE.md#paper-12) and [XIII](CONCORDANCE.md#paper-13) | Counting width can use arbitrarily slowly growing unused space. The arithmetic result uses a power bound. For full-size Boolean patterns the converses require a bound on the number of types, and the arithmetic obstruction requires power growth of deletions along a subsequence. The pinning upper bound used in XII is independent of the extraction in XIII. |
| [XIV](CONCORDANCE.md#paper-14) | A source cubic network can have parallel edges. The output is simple. The four exponents allow the specified choices of field and coefficients at each power. The cut lower bound and the ordinary spectral upper bound give both the infimum and the limit. |
| [XV](CONCORDANCE.md#paper-15) | The separate transfers specify the source promise, the word model, deterministic or randomized reductions, and the comparison required of every estimate in the error interval. |
| [XVI](CONCORDANCE.md#paper-16) and [XVII](CONCORDANCE.md#paper-17) | The main route goes from bounded-degree Label Cover through four-query parity and twelve checkers per contact. The smaller six-checker variant has an extra premise. The graph is the input, tensor order grows and each local dimension is eight. The seven objectives have separate promise problems. |

The [source assumption](../../lean/tensor-frontier/TensorFrontier/EdgeSource.lean) for the final numerical theorem is explicit. Paper XVII, Section 1 identifies the external result, the soundness constant and the convention on words. The [numerical proof guide](../../lean/tensor-frontier/docs/PARITY.md) gives the formal dependencies. For the arithmetic results, the geometric existence hypothesis found in some intermediate statements is discharged in the full development. See the [existence proof](../../lean/tensor-frontier/TensorFrontier/FlatExistence.lean) and [final statements](../../lean/tensor-frontier/TensorFrontier/ArithmeticResults.lean).

## Reproducing the document checks

Use a checkout of the repository and run the commands from the directory containing this file, `collections/tensor-frontier/`. The document tools were tested with Python 3.12.2, PyMuPDF 1.25.3 and Tectonic 0.17.0. The two finite checks use only the Python standard library.

```sh
python -B tools/check_certificates.py
python -B tools/check_parity.py
```

- **Paper II.** The script reads the five tables in the LaTeX source, includes the reflections of all 320 entries and recomputes the signed coefficients. It compares the resulting 640 terms and 495 residual coefficients with the five Lean data files.
- **Papers XVI and XVII.** The script recomputes the 144 cases in the cycle inequalities and checks all 256 pairs of four-bit words from the printed positions. It checks the parity gap, both header scalings, the strict margins and the conditional six-checker ratio with rational arithmetic.

To check the supplied PDFs and both indexes, use a Python environment containing PyMuPDF. The check is offline after installation.

```sh
python -m pip install PyMuPDF==1.25.3
python -B tools/build.py --check
```

This command includes both finite checks. It verifies the pinned Lean source manifest, reads the type index, verifies complete coverage in [catalog.json](tools/catalog.json), and compares the article and PDF hashes with [page-map.json](tools/page-map.json). It also checks bibliography keys, numbered references to companion papers, PDF destinations, article text after assembly and exact regeneration of both indexes. The saved number and page data come from LaTeX auxiliary files. Rebuilding replaces those data.

For a full document build, put Tectonic on the executable search path and run **one** of the following commands. The first can fetch TeX packages. The second requires a populated local TeX cache.

```sh
python -B tools/build.py
python -B tools/build.py --cached
```

The build compiles the 17 independent LaTeX files in a fresh temporary directory, assembles the PDF, regenerates both indexes and repeats the checks. Exact PDF bytes may depend on the TeX bundle and build date. Each individual [LaTeX source](README.md#papers) also compiles on its own with Tectonic and includes its bibliography, diagrams and certificates. The [path definitions](tools/paths.py) locate the numbered files in their subject folders.

## Results for this edition

- The clean document build passed. The standalone PDFs link to this collection, their own concordance sections and all 33 companion bibliography entries. The combined PDF replaces these links with local navigation. The collected edition contains 133 pages, including five pages of front matter. All 159 outline entries, 741 internal links and 147 external link annotations passed the document checks.
- The articles cite 33 distinct external bibliography entries. References to external Lean sources use pinned revisions. There are 110 citations to companion papers and 101 numbered targets checked in those citation locators. Range endpoints are counted separately. A PDF can have multiple link areas for the same URL. The local checker compares the companion links with the repository paths and checks the URL text in the PDF. It does not query live servers.
- Page checks covered paper titles and headings, embedded fonts, margins, missing characters, references and all 359 labeled locations. Rendered pages were inspected, including the diagrams and certificate tables. The offline reader was tested with all declarations expanded and with filters on desktop and narrow layouts.
- The Lean project matches all 675 files in the source distribution, including [its manifest](../../lean/tensor-frontier/SOURCE.sha256). The earlier complete build covered 640 local library modules. The axiom inventory covered 11,216 local declarations, including generated ones, with only `propext`, `Classical.choice` and `Quot.sound` permitted. The core passed a separate fresh replay. The full fresh replay was interrupted. The document build runs no new Lean checks.

For Lean reproduction use the separate [build instructions](../../lean/tensor-frontier/docs/BUILD.md), [verification record](../../lean/tensor-frontier/STATUS.md) and [third-party notices](../../lean/tensor-frontier/THIRD_PARTY.md).
