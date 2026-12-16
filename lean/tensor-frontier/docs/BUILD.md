# Reproducing the checks

Use a fresh working directory on a native Linux filesystem. In WSL, extract under the Linux home directory. A shared Windows mount is slow for projects with tens of thousands of small imports. There are no Python package dependencies. Install Python 3.10 or later, Git, and [elan](https://github.com/leanprover/elan) with its executables on the search path.

## What to run

Run from the directory containing [lean-toolchain](../lean-toolchain). The first command selects the pinned toolchain through elan. The four verification commands are alternatives, ordered by increasing coverage and resource use.

```sh
lean --version
export LEAN_NUM_THREADS=2
python3 -B verify.py --mathlib-only
python3 -B verify.py
python3 -B verify.py --plane --jobs 2
python3 -B verify.py --full --jobs 2
```

The last command covers all the results. A successful run ends with `Verification complete.` and the number of audit reports. Check the exit code. Read [STATUS](../STATUS.md) for the actual runs and [README](../README.md) for what the scopes prove.

| Need | Smallest scope |
| --- | --- |
| Metric part of the odd-cycle conjecture, both expander counterexamples, counting width versus logical vertex cover, the counting dichotomies for growing slack and bounded type count, the single-biclique separation on binary inputs, two-stack computation and the four-query parity test, the bipartite amplifier, graph cut identities and tensor-power limits | Mathlib only |
| Full odd-cycle complement result, all three implications for Conjecture 7.7, the orbit characterizations on rectangles, graph rank identities, approximation reduction | Core |
| Arithmetic arguments with a spectral-flat hypothesis visible in each top-level implication | Core |
| Odd-order growth with no spectral hypothesis | Plane |
| Arithmetic conclusions with the spectral hypothesis discharged by a checked theorem | Full |

In the smallest scope, [verify.py](../verify.py) reads the 35 root imports of [AuditMathlib.lean](../AuditMathlib.lean), requests the cache for the required Mathlib modules and runs Lake on just these roots. It checks 175 named results from the core audit. These are included in the cumulative report counts. This path needs no OpenAI, Lemmata or fixed-point source checkout. It does need the packages in the Lake manifest.

For core and larger scopes, [verify.py](../verify.py) prepares sources, gets the Mathlib cache, runs `lake build TensorFrontier`, and checks [Audit.lean](../Audit.lean). In the extended scopes, it then calls [build_full.py](../build_full.py) to compile the extra imports. It separately checks the local bridge files and [AuditPlane.lean](../AuditPlane.lean). The full run also builds [Full.lean](../Full.lean) and checks [AuditFull.lean](../AuditFull.lean). Each report must occur exactly once with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. This test covers the listed declarations. The inventory below additionally traverses the local declarations in all imported library modules.

### How large is the complete build?

The full extra build graph contains 18,811 modules, including overlaps with the smaller builds. That count excludes Lean, Mathlib and the local library. The [existence theorem](../TensorFrontier/FlatExistence.lean) has a short local proof but pulls in most of the upstream hierarchy. Allow many hours and tens of GiB of fast local storage. Reserve additional space for Git objects, toolchains, caches, and logs. On the reference machine the OpenAI build products alone occupied about 24 GiB before completion, in addition to about 6 GiB for Mathlib's compiled library.

`LEAN_NUM_THREADS` controls the Lake portion. The separate extra builder uses `--jobs` processes with `--threads` threads per process (defaults 4 and 2). Lower the number of jobs if memory is scarce. Large imports dominate memory. A single job can still require considerable RAM. Do not run two builders in the same working directory.

<a id="low-maps"></a>

### Memory maps on Linux

Inspect the machine before starting the full graph.

```sh
cat /proc/sys/vm/max_map_count
free -h
df -h .
```

The reference WSL system's limit of 65,530 mappings was sufficient for the plane but too low for the largest imports with the stock executable. A failure to create a region can occur even with free physical memory. See the [upstream technical note](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/README.md#technical-note-mmap). No script here changes kernel settings.

For the pinned stock toolchain on Linux or WSL, first try the following commands. They require symlinks and a native Linux filesystem. The glibc setting affects only this shell and its children. The final replay can be much slower than checking individual proofs.

```sh
export LEAN_NUM_THREADS=2
export GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1
python3 -B verify.py --full --low-maps --jobs 1 --threads 2
python3 -B inventory.py --full --low-maps --check
python3 -B replay.py --full --low-maps --focused TensorFrontier.Cubic.Hardness.Machine.eval_pipe
python3 -B replay.py --full --low-maps
```

[lowmaps.py](../lowmaps.py) puts a temporary directory first on `LEAN_PATH`. It links the same Mathlib `.olean`, `.olean.server` and `.olean.private` files and checks the identity of each link. It omits optional compiler intermediate representations (IR) during replay. For elaboration it also links IR for tactics and other libraries selected by a rule specific to this Mathlib revision. See [Lean's module loader](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Environment.lean#L2093). The helper leaves all source, proof and cache files in place. It only changes the search path for the extended builds and the requested inspection commands. The ordinary Lake build of the core runs first with its usual path.

The reduced path keeps `Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno` because its specialization of `Function.update` is needed by `OAI.ThreeFlat.Diagonal.NavigationRootPublication`. If a job of [build_full.py](../build_full.py) exits with a regular Lean error (code 1), the script retries that job once on the original Lake search path with all compiler IR present. Both attempts use the same Lean command and type checks. Any final error fails the build. This fallback does not catch termination by a signal.

This option is specific to the pinned sources. If a new import requires an omitted runtime implementation, the command may fail during elaboration. For very large imports or a lower mapping limit, an alternative is a matching Lean build with `-DMMAP=OFF`. The [pinned Lean source](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52) and `lean --version` must agree with the standard toolchain. Point `--extra-lean` to the executable itself. For example, on a glibc system with an existing alternate build, use these commands, changing the first line to the local path.

```sh
ALT=/path/to/matching/bin/lean
"$ALT" --version
export LEAN_NUM_THREADS=1
export GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1
python3 -B verify.py --full --extra-lean "$ALT" --jobs 1 --threads 2
python3 -B inventory.py --full --check --extra-lean "$ALT"
python3 -B replay.py --full --extra-lean "$ALT"
```

This setup uses the ordinary pinned toolchain for Lake and the core. It uses the alternate Lean for extended dependencies, bridge files, extended audits, and the inventory. The replay command looks beside the alternate executable for `leanchecker`. If absent, append `--interpreted` to run the pinned toolchain's `LeanChecker.lean` with the alternate Lean. Neither replay method requires trusting the earlier elaborator run as a proof checker. Both rely on Lean's own kernel.

## Pinned sources and caching

- The toolchain is Lean 4.34.1 at `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib is at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Keep [lake-manifest.json](../lake-manifest.json) and [lakefile.toml](../lakefile.toml) together.
- [prepare.py](../prepare.py) requests only the Git revisions listed in [third-party notices](../THIRD_PARTY.md). It follows the imports needed by the chosen scope, checks each existing dependency source against the selected Git blob after the specified compatibility edits, and fails on a mismatch. It also installs upstream notices. The three source directories it creates are ignored by Git.
- [compat.py](../compat.py) describes all four file adaptations. The backported Mathlib source must have SHA-256 `1a7b3f9fd3aa78cb84cbcd5aca1a4f6282f8dfa4bde62ddce2b29eaa61929e02`. The script checks even an already cached copy at `.lake/BaseChange.lean`.
- With an existing complete Mathlib cache, pass `--no-cache-download` to skip `lake exe cache get`. This does not disable Git downloads for missing sources. The example below uses three local clones containing the pinned commits. The clones need no particular working-tree state. Git reads the objects by revision. To work offline, provision the Lean toolchain, the Lake packages and compiled cache, and the backport as well.
- The extra builder uses `.lake/full-logs` for diagnostics and cache keys. An extra module's key includes its source bytes, Lean version and the keys for its upstream dependencies in that graph. Objects already built by Lake in the same working directory can be reused. The keys are a speed optimization for a trusted working directory. They do not authenticate binary downloads. Use a clean source checkout for independent verification.
- Rerun the same command to resume an interrupted build. `--fresh-extra` forces the extra builder to recompile its dependency graph from source. It does not reinstall Lean or rebuild Mathlib. Keep the chosen scope and all version pins fixed if reusing artifacts. For a different pin, start in a new directory.

```sh
python3 -B verify.py --full --no-cache-download \
  --repository /path/to/openai-math \
  --lemmata-repository /path/to/lemmata \
  --fixed-repository /path/to/fixed-point-theorems-lean4
```

## Inspecting the compiled proofs

Use these commands after verification in the corresponding scope. On a machine with the mapping constraint above, pass `--low-maps` or the same `--extra-lean` option for the full scope.

```sh
python3 -B inventory.py --mathlib-only
python3 -B inventory.py
python3 -B inventory.py --plane
python3 -B inventory.py --full --check
python3 -B replay.py --mathlib-only
python3 -B replay.py --module TensorFrontier.WordMachine
python3 -B replay.py
python3 -B replay.py --plane
python3 -B replay.py --full
```

[inventory.py](../inventory.py) asks Lean to inspect compiled constants using [Inventory.lean](../tools/Inventory.lean). It compares the compiled project module list with the imports in the sources, checks the transitive axioms of local declarations, then prints types and traces named theorem references from each public audit entry through local definitions. The default output is `.lake/index/`. `--full --check` compares the generated text with [THEOREMS](THEOREMS.md) and [DEPENDENCIES](DEPENDENCIES.md). Maintainers can regenerate those files with `--full --write`. The second index documents which external proof references it tracks.

[replay.py](../replay.py) runs the pinned [leanchecker](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/LeanChecker.lean#L36-L38) with `--fresh`. It requires a compiled module and the checker's explicit confirmation of the selected target. The [kernel replay routine](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Replay.lean) checks declarations against a fresh environment. The imported closure includes the declarations of dependencies. The smallest target is `AuditMathlib`, saved by the `--mathlib-only` verification. The core target is `TensorFrontier`. The plane option runs that and `TensorFrontier.PlaneExistence` separately. The full target is `Full`, which imports the other scopes. This last check can take hours without interim output. Run the full inventory and replay sequentially on memory-constrained systems.

<a id="individual-checks"></a>

### Checking one theorem with all of its dependencies

[CheckProof.lean](../tools/CheckProof.lean) offers a more focused check with the same Lean kernel. After a build of at least the core, the first command below checks the odd-cycle conjecture. The second checks all logical declarations in the core. The third requires a full build.

```sh
python3 -B replay.py --module TensorFrontier.Tomar --focused TensorFrontier.OddGraph.conjecture_10_3
python3 -B replay.py --focused
python3 -B replay.py --full --focused TensorFrontier.Results.vfpt_lt_vw1
```

Choose the smallest compiled module containing the result. The default is `TensorFrontier`. Pass fully qualified Lean names after `--focused`. With no names, this option starts from all local logical declarations in the import closure of the selected module. Add `--low-maps` before `--focused` if needed. An equivalent direct command for the third example, using the ordinary search path, is `lake env lean --run tools/CheckProof.lean Full TensorFrontier.Results.vfpt_lt_vw1`.

The tool reads types, bodies and inductive families, follows dependencies transitively across library boundaries, and rejects unexpected axioms. It then asks `Lean.Kernel.Environment.replay` to check this set starting at `mkEmptyEnvironment`. It compares the types, universe parameters and available values after replay. The only local declarations excluded from the default roots are the compiler's partial `_unsafe_rec` companions. It rejects any reference to an unsafe or partial constant in the logical closure. This saves replaying unrelated imported declarations. Like the standard checker, it still needs to load the imports of its initial module.

Kernel acceptance, the axiom checks and the mathematical scope review answer different questions. In particular the source hardness hypothesis in the reduction theorem is part of its type. The verification commands cannot turn such a hypothesis into a conclusion. See [the references](../REFERENCES.md) for its precise source and interpretation.

<a id="reader"></a>

### Offline proof guide

The [guide builder](../tools/reader.py) packages the audited statements, source files, their individual axiom reports and the tracked proof references in one HTML document. It runs after a full build. It recomputes the data with Lean and rejects disagreement with either published index.

```sh
python3 -B tools/reader.py --output ../proof-reader.html
```

On a low-mapping Linux installation, add `--low-maps`. The output path must be new. Open the resulting document in a browser with JavaScript enabled. All search, navigation, source inspection and dependency paths work offline. Following a paper citation or an upstream source link uses the network. Search covers the visible theorem types, names, modules and short summaries of selected results. The left-hand menu filters the list by cumulative build scope.

Choose **Dependencies** to inspect direct references, the transitive set of reachable local declarations, or named theorems from the extra libraries. Choosing a reference gives one shortest path through the displayed graph. Each edge is a use in a type or body. A generated declaration can point to its file without a source line. Imported definitions, instances, facts internal to external proofs, and standard Lean and Mathlib lemmas are outside this particular index. Use kernel replay to check logical dependencies beyond that display.

The [short descriptions](../tools/guide.json) and [presentation](../tools/reader.html) are editorial aids. The formal claims are the Lean declarations. Nothing imports this guide during verification.

## Source-only handoff

[bundle.py](../bundle.py) takes an explicit set of project files, checks that every local Lean proof module is reachable from `Full.lean`, checks audit names against the statement index, and checks local links and source line ranges. These structural checks complement the Lean commands above. No Git checkout, network access or Lean installation is needed to inspect an already prepared source archive.

```sh
python3 -B tools/test_release.py
python3 -B bundle.py
python3 -B bundle.py --output ../TensorFrontier-Lean.zip
python3 -B bundle.py --check-zip ../TensorFrontier-Lean.zip
```

[The regression tests](../tools/test_release.py) cover malformed audit reports, missing imports, incorrect pins for the backported source, the reduced search path, the compiler retry, guide data, link checks and archive consistency. The output path must be new. The script creates a ZIP with fixed timestamps, file modes and ordering. It reads the archive back and compares every file with the sources. ZIP compression can vary across zlib releases. `SOURCE.sha256` inside the ZIP lists the SHA-256 hash of every bundled file except itself. From the extracted project directory, `sha256sum -c SOURCE.sha256` checks this list. To compare versions of the proofs independent of documentation edits, the script prints the hash of a second, sorted manifest covering the Lean sources, project configuration, Lake pins, toolchain and verification scripts. The packaging and display tools, their tests and the prose are excluded from that fingerprint. The archive manifest covers those files as well.

The archive includes no generated dependency directories, executable binaries or build products. Source hashes identify the files and help detect corruption. They provide no independent guarantee of authorship or mathematical correctness.
