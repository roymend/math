/- Adapted from OpenAI, openai/math, revision 231fff3d84657fd4e36282e32c099d048bbe6b68,
lean/OAI/LinearAlgebra/SpectralBooks/CopyLabelOneShot.lean and CopyLabelLimit.lean.
Licensed under Apache-2.0. Generalized from a pair of marked indices to
an arbitrary nonempty set of marked indices. See THIRD_PARTY.md. -/
import TensorFrontier.BroadcastClosure
import OAI.LinearAlgebra.SpectralBooks.CopyLabelPower

/-! # The price of one copy, with the finite interpolation overhead -/
noncomputable section
open OAI OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.Broadcast

variable {I K : Type} [Fintype I] [Field K] {k q : ℕ}

open OAI.MatrixMultiplication
variable [Nonempty I]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
  (c : ℝ)


omit [Fintype I] [Nonempty I] in
theorem group_nonzero {D H : Type} [Fintype D] [Fintype H]
    [Nonempty H] [Nonempty D] (σ : H → I) :
    ((Raw.diagonal H K D).group σ).coeff ≠ 0 := by
  apply ((Raw.diagonal H K D).group_ne_zero_iff σ).mpr
  intro e
  have he := congrFun e (fun _ => Classical.arbitrary D)
  rw [Raw.diagonal_coeff_at (Classical.arbitrary H),ite_eq_left (fun _ => rfl)] at he
  exact one_ne_zero he

variable (T : Raw.{0} I K) (σ : Old k → I) (z : I) (u : ∀ r, T.Leg (σ r) → Fin q)
  (agree : ∀ r x, T.coeff x ≠ 0 → u r (x (σ r)) = u none (x (σ none)))


include agree in
theorem one_step [Infinite K] (hc : 0 ≤ c) (hq : 0 < q) (hT : T.coeff ≠ 0) :
    rawLogPrice φ c (T.appendLabel z (Fin q) (fun x => u none (x (σ none)))) +
      rawLogPrice φ c ((Raw.diagonal (Old k) K (Fin 2)).group σ) * Real.logb 2 q ≤
    rawLogPrice φ c T +
      rawLogPrice φ c ((Raw.diagonal (All k) K (Fin 2)).group (extend σ z)) *
        Real.logb 2 (width k q) := by
  let : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let : Nonempty (Fin (width k q)) := Fin.pos_iff_nonempty.mp (Nat.succ_pos _)
  have h := rawLogPrice_le_of_restrictionClosure φ c hc (closure T σ z u agree)
  have e := ofRaw_eq_iff.mpr (factor T σ z (u none))
  have ep := congrArg (fun x : TensorClass I K => c * Real.logb 2 (φ.val x : ℝ)) e
  change rawLogPrice φ c (output T σ z (u none)) = rawLogPrice φ c _ at ep
  rw [ep, rawLogPrice_mul φ c _ _ ((T.appendLabel_nonzero_iff ..).mpr hT)
    (group_nonzero σ), rawLogPrice_mul φ c T _ hT (group_nonzero (extend σ z)),
    rawLogPrice_group_diagonal φ σ c (α := Fin q),
    rawLogPrice_group_diagonal φ (extend σ z) c (α := Fin (width k q)),
    Fintype.card_fin, Fintype.card_fin] at h
  exact h

theorem power_price {X Y : Raw.{0} I K} {m : ℕ} (h : ofRaw Y = ofRaw X ^ m) :
    rawLogPrice φ c Y = m * rawLogPrice φ c X := by
  let f := normalizedSpectrum.toRingHom φ
  change c * Real.logb 2 (f (ofRaw Y) : ℝ) = m * (c * Real.logb 2 (f (ofRaw X) : ℝ))
  rw [h, map_pow, NNReal.coe_pow, Real.logb_pow]
  ring

theorem overhead (k q m : ℕ) (hq : 0 < q) :
    Real.logb 2 (width k (q^m)) ≤ Real.logb 2 (2*((k:ℝ)+1)) + m * Real.logb 2 q := by
  have hp : 0 < q^m := pow_pos hq m
  have hsize : width k (q^m) ≤ 2*(k+1)*q^m := by
    have e : q^m-1+1 = q^m := Nat.sub_add_cancel hp
    unfold width
    nlinarith
  calc
    _ ≤ Real.logb 2 (2*((k:ℝ)+1)*(q:ℝ)^m) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by unfold width; positivity)
      exact_mod_cast hsize
    _ = _ := by rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]

include agree in
/-- Copying a shared label costs at most the increase in diagonal
price times the number of bits. The old tensor can have arbitrary
coefficients, including zeros. -/
theorem increment [Infinite K] (hc : 0 ≤ c) (hq : 0 < q) (hT : T.coeff ≠ 0) :
    rawLogPrice φ c (T.appendLabel z (Fin q) (fun x => u none (x (σ none)))) ≤
    rawLogPrice φ c T +
      (rawLogPrice φ c ((Raw.diagonal (All k) K (Fin 2)).group (extend σ z)) -
        rawLogPrice φ c ((Raw.diagonal (Old k) K (Fin 2)).group σ)) * Real.logb 2 q := by
  let a := rawLogPrice φ c T
  let b := rawLogPrice φ c (T.appendLabel z (Fin q) (fun x => u none (x (σ none))))
  let d := rawLogPrice φ c ((Raw.diagonal (Old k) K (Fin 2)).group σ)
  let δ := rawLogPrice φ c ((Raw.diagonal (All k) K (Fin 2)).group (extend σ z))
  let l := Real.logb 2 q
  let C := Real.logb 2 (2*((k:ℝ)+1))
  have hδ : 0 ≤ δ := rawLogPrice_nonneg φ hc _
  change b ≤ a + (δ-d)*l
  by_contra! bad
  have gap : 0 < b - (a + (δ-d)*l) := sub_pos.mpr bad
  obtain ⟨m,hm⟩ := exists_nat_gt (C * δ / (b - (a + (δ-d)*l)))
  let e : (Fin m → Fin q) ≃ Fin (q^m) := Fintype.equivFinOfCardEq (by simp)
  let v (r : Old k) (x : (T.powerTensor m).Leg (σ r)) := e (fun j => u r (x j))
  have h := one_step φ c (T.powerTensor m) σ z v
    (fun r => T.powerTensor_labels_match (u r) (u none) (agree r) m e) hc (pow_pos hq m)
    (T.powerTensor_ne_zero hT m)
  have base := power_price φ c (T.ofRaw_powerTensor m)
  have copy := power_price φ c
    (T.ofRaw_appendLabel_power z (fun x => u none (x (σ none))) m e)
  change rawLogPrice φ c ((T.powerTensor m).appendLabel z (Fin (q^m))
    (fun x => v none (x (σ none)))) = m*b at copy
  rw [copy,base,Nat.cast_pow,Real.logb_pow] at h
  have upper := mul_le_mul_of_nonneg_left (overhead k q m hq) hδ
  have large := (div_lt_iff₀ gap).mp hm
  have final : (m:ℝ)*b + d*(m*l) ≤ m*a + δ*(C+m*l) := h.trans (add_le_add_right upper _)
  linarith

end TensorFrontier.Broadcast
