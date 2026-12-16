# Lower bounds for a dense solve and a Frobenius-twisted product

[Mathematics](../../) · [Lean projects](../) · [Algebraic complexity](../../complexity-theory/algebraic-complexity/) · [Tensor geometry](../../tensor-geometry/)

The three papers share this Lean development. The two applications are independent of one another. The geometry paper gives the common construction.

| Paper | Read | Lean entry points in `PrimeBounds` |
|---|---|---|
| A superquadratic lower bound for one dense linear solve | [PDF](../../complexity-theory/algebraic-complexity/papers/LinearSolve.pdf) · [TeX](../../complexity-theory/algebraic-complexity/papers/LinearSolve.tex) | `dense_solve`, `single_coordinate`, `ordinary_solve`, `superquadratic` |
| A lower bound for Frobenius-twisted matrix multiplication in characteristic two | [PDF](../../complexity-theory/algebraic-complexity/papers/Frobenius.pdf) · [TeX](../../complexity-theory/algebraic-complexity/papers/Frobenius.tex) | `twisted_trace`, `twisted_product`, `right_twisted_product` |
| Adding a Euclidean sheet to a spectral space | [PDF](../../tensor-geometry/papers/Sheets.pdf) · [TeX](../../tensor-geometry/papers/Sheets.tex) | `relative_sheet`, `opposite_plane`, `spine_bound`, `unit_tip_price`, `Twist.three_cost` |

The underlying tensor inequalities are `word_cost` and `ordered_polar`. See [the theorem statements](PrimeBounds.lean), [the circuit predicates](PrimeBounds/Core.lean), [the sheet theorem](PrimeBounds/Statements.lean) and the [paper-to-proof guide](PROOFS.md). [Sources and acknowledgments](SOURCES.md) gives the dependency revisions and licenses.

## Results

**One dense solve over any field.** Let $M$ and $b$ be independent generic inputs of dimensions $n\times n$ and $n$. For every sufficiently large $n$, every field and any prescribed coordinate of $M^{-1}b$, the number $s$ of charged operations satisfies

$$
s\ \ge\ 10^{-18}\frac{n^2\log_2 n}{(\log_2\log_2 n)^{3/2}}.
$$

The threshold is independent of the field. Even linear combinations with coefficients from the common kernel of all first derivatives are free. In characteristic $p$, these coefficients include every $p$-th power in the rational function field. This proves superquadratic cost, leaving open the question of an exponent strictly greater than two in fixed positive characteristic.

**Frobenius-twisted multiplication in characteristic two.** Write $X^{[2]}$ for entrywise squaring. Computing the scalar $\operatorname{tr}(X^{[2]}YZ)$ or all entries of either $X^{[2]}Y$ or $XY^{[2]}$ requires $\Omega(n^{2+1/90000})$ charged operations. Here the free coefficients are elements of the base field. Squaring an input costs a multiplication. The finite bounds in `twisted_trace_finite`, `twisted_product_finite` and `right_twisted_product_finite` apply in every positive dimension.

**What counts as a computation.** The [program definition](PrimeBounds/Program.lean) allows unlimited reuse of values, free linear combinations, products and division by nonzero rational functions. Size counts multiplication and division gates. Correctness means equality of formal rational functions. In particular, over a finite field, an algorithm required to agree only on field-valued points is outside the claim.

**Relative geometry.** The [sheet theorem](PrimeBounds/Statements.lean) attaches a Euclidean half-ball to a specified flat while preserving prices throughout the old space. Its distance identity is used in two ways. In the solver proof, one can attach more sheets at different hyperplanes. In the characteristic-two proof, a segment in a new sheet can be opposite every direction of an old plane.

## Verification

The release uses Lean 4.34.1 and pinned Mathlib. The commands below run in the directory containing this README, on Linux with Git, Python 3.10 or later, and Lean and Lake available through Elan. Use a native Linux filesystem for large builds.

### Full proof

```sh
python3 verify.py
```

The verifier obtains the pinned sources, runs `lake exe cache get` for Mathlib and checks the required Lean modules in dependency order. It then checks the reports in [PrimeBounds/Checks.lean](PrimeBounds/Checks.lean) and [Audit.lean](Audit.lean). It rejects missing reports and any dependency outside `propext`, `Classical.choice` and `Quot.sound`. All local sources compile with warnings treated as errors. The logs for the two axiom checks are kept under `.lake/verification/`.

The full proof uses the [OpenAI family 379 formalization](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/379.md), including the construction of spectral flats over all fields. This import has a large footprint. It brings in 18,811 dependency modules in addition to Mathlib and the sources in this directory. Allow substantial time, disk space and memory. A single compilation job is the default. Use `--jobs` and `--threads` to control process and per-process parallelism.

On Linux, a low `vm.max_map_count` can prevent Lean from loading large imports. If the limit is 65,530, the following command uses the standard Lean executable with fewer memory mappings.

```sh
python3 verify.py --low-maps --threads 1 --replay
```

For modules whose project dependency graph contains at least 7,000 nodes, this option uses Lean's `--setup` interface. It keeps the source imports and all public, server and private `.olean` data. It skips loading compiler intermediate code (`.ir.sig` and `.ir`) for selected Mathlib modules. The selection is in `low_map_artifacts` in [verify.py](verify.py). The option is specific to this project and its pinned Mathlib. It leaves the kernel and all stored proof terms unchanged.

The [upstream build note](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/README.md) describes another option, building Lean with `-DMMAP=OFF`. Use an executable with matching version and commit as follows.

```sh
GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1 \
  python3 verify.py --lean /path/to/matching/bin/lean
```

### Smaller component check

```sh
python3 verify.py --core
```

This checks the new mathematical arguments with the existence of finite-dimensional spectral flats over each field as an explicit parameter. It checks the sheet theorem directly. It stops before the two large hierarchy imports that discharge the parameter in [PrimeBounds.lean](PrimeBounds.lean). To check the unconditional conclusions, run the full command afterward.

### Kernel replay

```sh
python3 verify.py --replay
```

Add `--replay` to either build to run [Replay.lean](Replay.lean) after elaboration. The program reads the public and private declarations in the object files, starting at the names in the selected `#print axioms` reports. It collects the constants used by their types and proof terms, including the required inductive blocks. It checks each axiom against the signature in the installed `Init` modules and sends the selected declarations to `Lean.Kernel.Environment.replay` in an empty environment at trust level zero. The replay uses the standard executable from `lean-toolchain` even if a separate matching executable was used for elaboration.

The two checks answer different questions. Compilation checks the sources, including the statement of each theorem. Replay checks the stored proofs again, including their dependencies from Mathlib and the public formalizations. Both use Lean's kernel.

### Checks on this version

All 110 proof and audit modules compiled with Lean 4.34.1, including a check with the standard Elan executable for every local module. The 40 component reports and 15 final reports each list exactly `propext`, `Classical.choice` and `Quot.sound`. This includes `OAI.Hierarchy.prime_flats`. The final bounds have no outstanding hypothesis about the existence of flats. The component proofs were also checked with `leanchecker`.

The full check used a local cache for 17,652 of the 18,811 public dependency modules, after comparing the pinned sources, Lean version, package revisions and recursive build keys. The other 1,159 modules were compiled for this project. For the largest imports on Linux, a build of the same Lean revision used its existing allocation fallback for `.ir.sig` files to stay within the limit on memory mappings. This changes how compiler data is read and leaves the kernel unchanged.

As a separate check, the standard Elan executable recompiled `PrimeBounds`, both audit modules and the OpenAI modules `PaperBounds`, `PaperBoundsFromPurchasedHosts` and `PrimeFlats`. With `--low-maps` enabled for the large imports, all six `.olean` files and both axiom reports matched the original build byte for byte.

The standard Elan distribution of Lean checked the 55 named declarations and their dependencies from an empty kernel environment at trust level zero. The replay checked 303,409 declarations and took about 7 hours 26 minutes using one Lean thread on the verification machine. This time excludes compilation. The comparison of the written proofs with the formal development is documented in the [paper-to-proof guide](PROOFS.md).

### Repeating a build

The verifier reuses matching local build records and always repeats the selected axiom reports. Use `--fresh` to bypass those records. The `--no-download` flag skips the Mathlib cache download when the pinned Lake packages and their build outputs are already available. It does not suppress missing Git fetches.

[prepare.py](prepare.py) can also be run by itself to materialize the source closure. Both scripts accept `--oai`, `--lemmata` and `--fixedpointtheorems` pointing to existing Git repositories containing the pinned commits, plus `--backport` pointing to the pinned Mathlib file. Run `python3 verify.py --help` for all options.

### Building the papers

Each TeX file is self-contained, including its diagrams and bibliography. From this directory, run

```sh
tectonic --untrusted ../../tensor-geometry/papers/Sheets.tex
tectonic --untrusted ../../complexity-theory/algebraic-complexity/papers/LinearSolve.tex
tectonic --untrusted ../../complexity-theory/algebraic-complexity/papers/Frobenius.tex
```

The manuscripts and formalizations were prepared with OpenAI Codex.
