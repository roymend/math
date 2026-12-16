import TensorFrontier.RankModel

/-! # The spectral maximum in the logarithmic convention -/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.GraphPrice

variable {n d : ℕ} {F : Type*} [Field F]

variable {I : Type} [Fintype I] [Nonempty I] {V : I → Type} [∀ i, Fintype (V i)]
  (T : ArrayTensor F V)

theorem log_rate (hd : 2 ≤ d) (s r : ℕ) (hr : 1 ≤ r) :
    (d:ℝ)^(Real.logb d r / (s:ℝ)) = (r:ℝ)^((s:ℝ)⁻¹) := by
  have h : (1:ℝ) < d := by exact_mod_cast hd
  rw [div_eq_mul_inv,Real.rpow_mul (by positivity),Real.rpow_logb (by positivity)
    h.ne' (by exact_mod_cast (show 0 < r from hr))]

omit [Nonempty I] [∀ i, Fintype (V i)] in
theorem exponent_le_cost (hd : 2 ≤ d) {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (h : (T.power s).RankLE r) : T.exponent d ≤ Real.logb d r / s := by
  refine csInf_le ?_ ⟨s,r,hs,hr,h,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨k,v,_,hv,_,rfl⟩
  have a : 1 ≤ (v:ℝ) := by exact_mod_cast hv
  exact div_nonneg (Real.logb_nonneg (by exact_mod_cast hd : (1:ℝ) < d) a)
    (Nat.cast_nonneg _)

theorem rank_rpow (hd : 2 ≤ d) (ht : ∃ x, T x ≠ 0) :
    asymptoticRank (ofRaw (body T)) = (d:ℝ)^(T.exponent d) := by
  have h : (1:ℝ) < d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  let A := ofRaw (body T)
  apply le_antisymm
  · have lo : 0 < asymptoticRank A := by
      apply lt_of_lt_of_le zero_lt_one
      apply le_ciInf
      intro i
      apply Real.one_le_rpow _ (by positivity)
      exact_mod_cast rank_pos T ht (i+1)
    rw [← Real.logb_le_iff_le_rpow h lo]
    let _ (i : I) : Nonempty (V i) := ⟨ht.choose i⟩
    apply ArrayTensor.exponent_lower
    intro s r hs hr hrank
    rw [Real.logb_le_iff_le_rpow h lo,log_rate hd s r hr]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have rk : rank (A^(k+1)) ≤ r := rank_le_of_le (by
      rw [cp_iff,power_class] at hrank; exact hrank)
    unfold SiteTensor.asymptoticRank
    apply le_trans (ciInf_le ⟨0,by rintro _ ⟨v,rfl⟩; positivity⟩ k)
    rw [Nat.cast_succ]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast rk) (by positivity)
  · apply le_ciInf
    intro k
    have r := rank_pos T ht (k+1)
    have e := exponent_le_cost T hd (Nat.succ_pos _) r (rank_power T (k+1))
    have u := Real.rpow_le_rpow_of_exponent_le h.le e
    rw [log_rate hd _ _ r,Nat.cast_succ] at u
    exact u

abbrev Point (F : Type*) [Field F] (I : Type) [Fintype I] [Nonempty I] :=
  normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop)

theorem spectral_value [Nontrivial I] (hd : 2 ≤ d) (ht : ∃ x, T x ≠ 0) :
    ∃ φ : Point F I, Real.logb 2 (φ.val (ofRaw (body T)) : ℝ) = T.exponent d * Real.logb 2 d := by
  obtain ⟨φ,hφ⟩ := exists_spectral_value_eq_asymptoticRank (ofRaw (body T))
  exact ⟨φ,by rw [hφ,rank_rpow T hd ht,Real.logb,Real.logb,Real.log_rpow (by positivity),mul_div_assoc]⟩

end TensorFrontier.GraphPrice
