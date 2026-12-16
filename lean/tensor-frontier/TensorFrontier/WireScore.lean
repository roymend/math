/- Adapted from Wang, Cao, Li and Gao, MechMath/tensor-rank,
revision 021c79dad1d3eed98fb30111c1b64e96103529db,
OddCycleTarget/CliqueMass.lean. Apache-2.0.
Modified for TensorFrontier and the pinned OpenAI and Lemmata sources.
See THIRD_PARTY.md. -/
import TensorFrontier.RankPrice
import OAI.LinearAlgebra.SpectralBooks.TensorGroupCompose
import OAI.LinearAlgebra.SpectralBooks.FinitePlacementDiameter
import OAI.LinearAlgebra.SpectralBooks.CopyLabelOneShot

/-! # Evaluating a wire product at a spectral point -/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.GraphPrice

variable {n d : ℕ} {F : Type*} [Field F]

variable {m : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] in
theorem wire_ne (F : Type*) [Field F] (hd : 0 < d) (i j : Fin n) :
    wire F d i j ≠ 0 := by
  rw [wire,ne_eq,ofRaw_eq_zero_iff]
  apply ((Raw.diagonal (Fin 2) F (Fin d)).group_ne_zero_iff _).mpr
  intro h
  have hh := congrFun h (fun _ => (⟨0,hd⟩ : Fin d))
  rw [Raw.diagonal_coeff_at 0,ite_eq_left (fun _ => rfl)] at hh
  exact one_ne_zero hh

variable (φ : Point F (Fin m))

theorem log_wire (hd : 0 < d) (i j : Fin m) :
    Real.logb 2 (φ.val (wire F d i j) : ℝ) =
    rawWireDistance φ 1 i j * Real.logb 2 d := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have h := rawLogPrice_group_diagonal φ ![i,j] 1 (α := Fin d)
  rw [Fintype.card_fin, rawLogPrice, one_mul] at h
  exact h

omit [NeZero n] in
theorem wire_sum (hd : 0 < d) (H : Fin n → Finset (Fin n)) (p : Fin n → Fin m) :
    Real.logb 2 (φ.val (∏ i, ∏ j ∈ H i, wire F d (p i) (p j)) : ℝ) =
      (∑ i, ∑ j ∈ H i, rawWireDistance φ 1 (p i) (p j))*Real.logb 2 d := by
  let g := normalizedSpectrum.toRingHom φ
  let f (i j : Fin n) := (g (wire F d (p i) (p j)) : ℝ)
  have hf (i j : Fin n) : 0 < f i j :=
    NNReal.coe_pos.mpr (spectral_value_pos φ (wire_ne F hd _ _))
  change Real.logb 2 (g _ : ℝ) = _
  simp only [map_prod,NNReal.coe_prod]
  rw [Real.logb_prod _ _ (fun i _ => (prod_pos (fun j _ => hf i j)).ne'),sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Real.logb_prod _ _ (fun j _ => (hf i j).ne'),sum_mul]
  exact sum_congr rfl fun j _ => log_wire φ hd _ _

omit [NeZero n] [NeZero m] in
theorem graph_ne (E : Fin n → Fin n → Prop) (sym : ∀ i j, E i j → E j i)
    (F : Type*) [Field F] (hd : 0 < d) : ∃ x, graphTensor F E sym d x ≠ 0 := by
  exact ⟨fun _ _ => ⟨0,hd⟩,by simp [graphTensor]⟩

theorem graph_max [Nontrivial (Fin n)] (F : Type*) [Field F]
    (E : Fin n → Fin n → Prop) (sym : ∀ i j, E i j → E j i) (ir : ∀ i, ¬ E i i)
    (hd : 2 ≤ d) :
    ∃ ψ : Point F (Fin n), (graphTensor F E sym d).exponent d =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j => i < j ∧ E i j), rawWireDistance ψ 1 i j := by
  obtain ⟨ψ,hψ⟩ := spectral_value (graphTensor F E sym d) hd (graph_ne E sym F (by omega))
  rw [class_product F E sym ir,product] at hψ
  have h := wire_sum ψ (by omega : 0 < d)
    (fun i => univ.filter (fun j => i < j ∧ E i j)) id
  have hp : 0 < Real.logb 2 d := Real.logb_pos (by norm_num) (by exact_mod_cast hd)
  exact ⟨ψ,mul_right_cancel₀ hp.ne' (hψ.symm.trans h)⟩

end TensorFrontier.GraphPrice
