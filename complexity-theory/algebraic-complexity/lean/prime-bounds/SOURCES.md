# Sources and acknowledgments

The three articles contain their own bibliographies. This file records the sources of the Lean development, the changes used when preparing the build, and the location of license notices.

## Spectral geometry

We use the [OpenAI family 379 development](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/379.md) at commit `231fff3d84657fd4e36282e32c099d048bbe6b68`. The pinned sources are recovered from Git without changes. The flat existence input is the composition of two Lean results.

* In [PrimeFlats.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Hierarchy/PrimeFlats.lean), `OAI.Hierarchy.prime_flats` supplies unbounded dimensions over prime fields.
* In [PaperBounds.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Hierarchy/PaperBounds.lean), `OAI.Hierarchy.UnboundedPrimeFieldFlats.all_dimensions` transfers this to any field and finite dimension.

Two source files adapt parts of the [OpenAI spectral books library](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/LinearAlgebra/SpectralBooks). Both identify the changes in their headers.

* [Doubling.lean](PrimeBounds/Doubling.lean) adapts `GridPriceRealization` and `GridDiagonalFormat`. The two lists in the doubling argument may differ. One can carry arbitrary old sites.
* [Outward.lean](PrimeBounds/Outward.lean) adapts `Book/BookOutward`, `FacetChart` and `CrossDistance`. The comparison applies to points anywhere in the original space.

The adapted material is under the [Apache License 2.0](licenses/Apache-2.0.txt), reproduced from [OpenAI's Lean license](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/LICENSE).

## Build dependencies

Lean 4.34.1 is fixed by [lean-toolchain](lean-toolchain). The Mathlib revision is [d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The remaining Lake pins are recorded in [lake-manifest.json](lake-manifest.json).

The public dependency graph also uses the following sources. The exact compatibility edits are listed in `EDITS` in [prepare.py](prepare.py). Each edit checks for exactly one match in the pinned file. The affected proofs are checked by Lean.

* [Fixed Point Theorems in Lean 4](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838) at `770940ddf9878cf61952ed53d910b92bca841838`. Five modules are used. The cubical Sperner proofs need two `noncomputable` annotations, an equality lemma for `Fin`, a local elaborator transparency setting, and a simplified membership proof. The preparer retains the [MIT license](https://github.com/harfe/fixed-point-theorems-lean4/blob/770940ddf9878cf61952ed53d910b92bca841838/LICENSE) under `FixedPointTheorems/`.
* [Lemmata, Fock circuits](https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c/lean/Lemmata/FockCircuits) at `a2dd430f283febd755a6ee6932d0b0fdabfb330c`. The full build uses 37 modules. We redirect the sum-order import in `FiniteIdentity` and the exterior algebra import in `MatchingResidue`. The matrix subdirectory's [notice](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/lean/Lemmata/FockCircuits/Matrix/NOTICE.md) and Apache license are retained in place.
* Nailin Guan's [exterior-algebra base change](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/LinearAlgebra/ExteriorAlgebra/BaseChange.lean) from Mathlib v4.35.0 supplies the missing module. Its contents, including the Apache-2.0 notice, are unchanged. It is compiled under the file name `Lemmata/BaseChange.lean` after checking SHA-256 `1a7b3f9fd3aa78cb84cbcd5aca1a4f6282f8dfa4bde62ddce2b29eaa61929e02`.

Generated dependencies are excluded by [.gitignore](.gitignore). The verifier needs no local research notes or private Lean libraries.
