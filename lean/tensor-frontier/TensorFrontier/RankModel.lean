/- Adapted from Wang, Cao, Li and Gao, MechMath/tensor-rank,
revision 021c79dad1d3eed98fb30111c1b64e96103529db,
OddCycleTarget/SpectrumBridge.lean and CliqueCoordinates.lean. Apache-2.0.
Modified for TensorFrontier and the pinned OpenAI and Lemmata sources.
See THIRD_PARTY.md. -/
import TensorFrontier.PortModel
import TensorFrontier.RankBasis
import OAI.LinearAlgebra.SpectralBooks.StrassenRank
import OAI.LinearAlgebra.SpectralBooks.CopyLabelPower

/-!
# Equivalence of exact rank conventions

The proofs relate each particular array to the restriction class and
are independent of the graph representation.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.GraphPrice

variable {n d : ℕ} {F : Type*} [Field F]

variable {I : Type} [Fintype I] [Nonempty I] {V : I → Type} [∀ i, Fintype (V i)]
  (T : ArrayTensor F V)

theorem cp_iff (r : ℕ) : T.RankLE r ↔ ofRaw (body T) ≤ (r : TensorClass.{0} I F) := by
  rw [← ofRaw_diagonal_fin_eq_natCast I F r,ofRaw_le_iff]
  have diag : (body T).Restricts (Raw.diagonal I F (Fin r)) ↔
      Crossing.IsRestriction (A := fun _ : I => Fin r) (B := V) T
        (Crossing.basisTensor (fun (s : Fin r) (_ : I) => s)) := by
    unfold Raw.Restricts body Raw.diagonal Crossing.basisTensor Crossing.IsRestriction
    dsimp
    congr! 7
    split <;> simp_all
  rw [diag,Crossing.restriction_basisTensor_iff]
  exact ⟨fun ⟨a,h⟩ => ⟨fun i x s => a s i x,h⟩,fun ⟨M,h⟩ => ⟨fun s i x => M i x s,h⟩⟩

theorem power_class (s : ℕ) : ofRaw (body (T.power s)) = ofRaw (body T)^s :=
  (body T).ofRaw_powerTensor s

theorem rank_power (s : ℕ) : (T.power s).RankLE (rank (ofRaw (body T)^s)) := by
  rw [cp_iff,power_class]
  exact le_rank _

theorem rank_pos (ht : ∃ x, T x ≠ 0) (s : ℕ) : 1 ≤ rank (ofRaw (body T)^s) := by
  by_contra! h
  have z := rank_power T s
  rw [show rank (ofRaw (body T)^s) = 0 by omega] at z
  obtain ⟨a,ha⟩ := z
  obtain ⟨x,hx⟩ := ht
  have hh := ha (fun i _ => x i)
  simp [ArrayTensor.power,pow_ne_zero _ hx] at hh

end TensorFrontier.GraphPrice
