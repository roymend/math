# Attribution and external code

## Adapted files in this source distribution

The source headers identify the adaptations. The two upstream projects below distribute the source used here under the [Apache License, Version 2.0](licenses/Apache-2.0.txt). Their copies of the license agree byte for byte. Retain those headers and the license when redistributing these files.

### OpenAI

[openai/math, Lean sources at `231fff3d84657fd4e36282e32c099d048bbe6b68`](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean). The following paths in the right column are relative to `lean/OAI/`. File extensions are omitted.

| Local modules | Sources and changes |
| --- | --- |
| `CutPrice`, `PartitionPrice` | `Hierarchy/FixedCutFamilyForcing`, `Hierarchy/ConnectedFormulaForcing`. The bounds accept arbitrary full-support weights. |
| `StateLower` | `Hierarchy/FixedGridCircuit`, `Hierarchy/FixedGraphABP`, `Hierarchy/FixedPathFormula`. The weighted lower bounds separate the inputs on placements and copying. |
| `Quadratic` | `Hierarchy/Interpolation`. The interpolation projection uses a general nonnegative integer statistic. |
| `Transfer`, `Window` | `Hierarchy/DegreeBorderProjection`. The map handles simultaneous truncation and sums of nonlinear substitutions. |
| `Broadcast` | `LinearAlgebra/SpectralBooks/CopyLabelTensor` and `CopyLabelOutput`. The set of current recipients can be any nonempty finite set. |
| `BroadcastClosure` | `LinearAlgebra/SpectralBooks/CopyLabelDegeneration`. Degeneration with the same general set of recipients. |
| `BroadcastPrice` | `LinearAlgebra/SpectralBooks/CopyLabelOneShot` and `CopyLabelLimit`. Price estimate with the same generalization. |
| `CostExtension` | `LinearAlgebra/SpectralBooks/IntervalWireBounds` and `SiteTensor/IntervalGenerators` in that directory. A one-sided price bound is imposed on a new generator. |

### Zhengyang Wang, Yichuan Cao, Hongbo Li and Xiao-Shan Gao

[MechMath/tensor-rank at `021c79dad1d3eed98fb30111c1b64e96103529db`](https://github.com/MechMath/tensor-rank/tree/021c79dad1d3eed98fb30111c1b64e96103529db/OddCycleTarget), companion to [Three-Block Bounds for the Asymptotic Rank of Weighted Graph Tensors](https://arxiv.org/abs/2611.37796). The following sources are in `OddCycleTarget/`. The adaptations use this project's array model and the pinned upstream libraries.

| Local modules | Source modules |
| --- | --- |
| `PortModel` | `CliqueCoordinates`, generalized to a loopless graph |
| `RankModel` | `SpectrumBridge` and `CliqueCoordinates` |
| `Complete` | `CliqueCoordinates` and `CliqueRankBridge` |
| `WireScore`, `ActualMass` | `CliqueMass` |
| `MassLift` | `MassTests` |

## Dependencies obtained at build time

The source archive excludes the generated dependency trees and all compilation products. [prepare.py](prepare.py) reads pinned Git objects. [compat.py](compat.py) records the exact compatibility edits. The build fails on unexpected contents in a file it would otherwise reuse.

* [OpenAI](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean) supplies the `OAI` modules. The script copies `lean/LICENSE` to `OAI/LICENSE` and does not edit the Lean files.
* [ZIB-IOL/lemmata](https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c) supplies `Lemmata`. See `Lemmata/TensorRank/LICENSE.txt` and `NOTICE.txt` after preparation. The extended builds also obtain `Lemmata/FockCircuits/Matrix/Apache-2.0.txt` and `NOTICE.md`. Two FockCircuits imports are redirected to compatible modules.
* [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838) supplies `FixedPointTheorems`. Its MIT license, copyright 2026 harfe, is copied to `FixedPointTheorems/LICENSE`. Compatibility changes in the two cubical Sperner files concern computability annotations, rewriting, elaboration and membership notation.
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) is resolved by Lake. The extended builds also fetch a [single exterior-algebra file from Mathlib v4.35.0](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/LinearAlgebra/ExteriorAlgebra/BaseChange.lean) as `Lemmata/BaseChange.lean`. The script checks its SHA-256 digest before use. See the [Mathlib license](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/LICENSE).
* [Lean 4.34.1](https://github.com/leanprover/lean4/tree/v4.34.1) and its toolchain are installed separately. See [lake-manifest.json](lake-manifest.json) for the exact transitive Lake packages.

The notices here describe upstream source rights. No choice of license for the authors' other contributions or the separate research manuscripts is implied.
