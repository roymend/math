# Lean proofs

[Mathematics](../) · [Tensor geometry](../tensor-geometry/) · [Complexity theory](../complexity-theory/) · [Geometric topology](../geometric-topology/) · [Collected papers](../collections/tensor-frontier/)

Four independent Lean 4 projects accompany 22 papers. Each directory has its own toolchain file, dependency pins and verifier. Start with the paper or theorem of interest and use the guide in the same row.

| Project | Papers | Match the mathematics to Lean | Reproduce |
| --- | --- | --- | --- |
| [TensorFrontier](tensor-frontier/) | [Papers I–XVII](../collections/tensor-frontier/README.md#papers) on tensor geometry, arithmetic complexity, graph polynomials and approximation | [Paper concordance](../collections/tensor-frontier/CONCORDANCE.md) · [Theorem statements](tensor-frontier/docs/THEOREMS.md) · [External dependencies](tensor-frontier/docs/DEPENDENCIES.md) | [Build options](tensor-frontier/docs/BUILD.md) · [Verification record](tensor-frontier/STATUS.md) |
| [PrimeBounds](prime-bounds/) | [Euclidean sheets](../tensor-geometry/papers/Sheets.pdf), [one dense solve over any field](../complexity-theory/algebraic-complexity/papers/LinearSolve.pdf) and [Frobenius-twisted multiplication](../complexity-theory/algebraic-complexity/papers/Frobenius.pdf) | [Proofs by section](prime-bounds/PROOFS.md) · [Sheet theorem](prime-bounds/PrimeBounds/Statements.lean#L22) · [Application theorems](prime-bounds/PrimeBounds.lean) | [Verification](prime-bounds/README.md#verification) · [Sources](prime-bounds/SOURCES.md) |
| [SingleSolve](single-solve/) | [The arithmetic exponent of one dense linear solve in characteristic zero](../complexity-theory/algebraic-complexity/papers/SolveExponent.pdf) | [Proof guide](../complexity-theory/algebraic-complexity/README.md#singlesolve) · [Characteristic zero](single-solve/SingleSolve/Exponent.lean) · [Uniform across fields](single-solve/SingleSolve/Across.lean) | [Verification](single-solve/README.md#verification) · [Audit](single-solve/Audit.lean) |
| [Kirby333](kirby-3-33/) | [Degree-one maps that increase Heegaard genus](../geometric-topology/degree-one-maps/degree-one.pdf) | [Conditional theorems](kirby-3-33/Kirby333.lean) · [Proof map](kirby-3-33/README.md#proof-map) · [External hypotheses](kirby-3-33/INPUTS.md) | [Build and audit](kirby-3-33/README.md#reproduce-the-check) · [Verification record](kirby-3-33/VERIFICATION.txt) |

## How to read a proof

For example, the [Euclidean sheet paper](../tensor-geometry/papers/Sheets.pdf) states its extension theorem as Theorem 1.1. The [section guide](prime-bounds/PROOFS.md#adding-a-euclidean-sheet-to-a-spectral-space) connects the argument to [`relative_sheet`](prime-bounds/PrimeBounds/Statements.lean#L22) and identifies where the two applications use the resulting estimates.

For a numbered paper, choose a theorem in the [concordance](../collections/tensor-frontier/CONCORDANCE.md). The article and source links locate the argument. Each declaration links to its printed Lean type and to the source line. The [offline index](../collections/tensor-frontier/proof-index.html) is searchable after downloading the repository.

## What was checked

All projects pin Lean 4.34.1. Their axiom reports allow only `propext`, `Classical.choice` and `Quot.sound`. A statement can still have explicit hypotheses. For example, the [numerical approximation theorem](tensor-frontier/TensorFrontier/EdgeAccuracy.lean) uses a [bounded-degree Label Cover premise](tensor-frontier/docs/PARITY.md#cover).

- **TensorFrontier** passed the full build and 484 named reports. An additional fresh kernel replay passed for the core. The full-library replay was interrupted. The [record](tensor-frontier/STATUS.md) explains the four build scopes, and the [source manifest](tensor-frontier/SOURCE.sha256) identifies the release files.
- **PrimeBounds** passed 55 named reports and a fresh kernel replay of those declarations and their dependencies. See the [checks on this version](prime-bounds/README.md#checks-on-this-version).
- **SingleSolve** provides [12 named checks](single-solve/Audit.lean) for the characteristic-zero and uniform results.
- **Kirby333** passed the build, [axiom audit](kirby-3-33/Audit.lean) of 767 declarations and kernel replay of 16 modules. The counterexample and limit are conditional on the [listed inputs](kirby-3-33/INPUTS.md). In particular, the formalization assumes the existence of compatible piecewise linear data satisfying the geometric laws used by the construction.

## Running the checks

Use the build instructions in the table for the full checks, including platform and resource requirements. The two larger projects fetch substantial pinned dependencies. The `TensorFrontier` full build supplies the spectral existence theorem used in the final arithmetic statements.

For a quick check of the `TensorFrontier` source release, run the following from the repository root with Python 3.10 or later. This checks the source inventory, audits and internal documentation links without compiling Lean.

```sh
python3 -B lean/tensor-frontier/bundle.py
python3 -B lean/tensor-frontier/tools/test_release.py
```

The [paper checks](../collections/tensor-frontier/CHECKS.md) also verify the hashes of the formal sources. The [third-party notices](tensor-frontier/THIRD_PARTY.md) describe the adapted modules and dependencies.
