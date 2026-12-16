import PrimeBounds.Projection

/-! # Lower bounds for projected lengths -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}

def score (q : ℕ) (s : Finset (End k)) (c : Count k) := ‖clip s (V q c)‖^2

theorem score_base (q : ℕ) (s : Finset (End k)) (c : Count k) : base c ≤ score q s c := by
  rw [score,norm_coords,base_eq q c]
  simp only [clip_common,clip_own]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  gcongr
  exact le_add_of_nonneg_right (by positivity)

theorem scores_together (q : ℕ) {s t : Finset (End k)} (h : Separate s t) (c : Count k) :
    ‖V q c‖^2 + base c ≤ score q s c + score q t (-c) := by
  have hs : (∑ r, (V q c (rim r))^2) ≤ (∑ r, (clip s (V q c) (rim r))^2) +
      (∑ r, (clip t (V q c) (rim r))^2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases he : Locked s (rim (q:=q) i)
    · simp [clip_coord,he,h.free he]
    · rw [clip_coord s,ite_eq_right he]
      exact le_add_of_nonneg_right (sq_nonneg _)
  rw [score,score,V_neg,clip_neg,norm_neg,base_eq q c,norm_coords,norm_coords,norm_coords]
  simp only [clip_spare,clip_common,clip_own]
  linarith [show 0 ≤ ∑ j, (V q c (.inl j))^2 by positivity]

def Direction (q : ℕ) (s : Finset (End k)) (c : Count k) (b : ℝ) : Prop :=
  ∃ p : Space k q, ‖p‖ = 1 ∧ Tangent s p ∧ b ≤ ⟪p,V q c⟫

theorem normalize {s : Finset (End k)} {c : Count k} {b : ℝ}
    (hb : 0 < b) (h : b^2 ≤ score q s c) : Direction q s c b := by
  let x := clip s (V q c)
  have hm : b ≤ ‖x‖ := le_of_sq_le_sq h (norm_nonneg _)
  have hx := hb.trans_le hm
  refine ⟨‖x‖⁻¹ • x,?_,(clip_tangent s _).smul _,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']
  · rw [real_inner_smul_left,show ⟪x,V q c⟫ = ‖x‖^2 from clip_inner ..,sq,← mul_assoc,
      inv_mul_cancel₀ hx.ne',one_mul]
    exact hm

theorem big_total (q : ℕ) (s : Finset (End k)) (c : Count k) (ht : 4 ≤ |total c|) :
    Direction q s c (2+1/25) := by
  refine normalize (by norm_num) (le_trans ?_ (score_base ..))
  have h₁ : (4:ℝ) ≤ (squareSum c : ℝ) := by exact_mod_cast ht.trans (squareSum_ge _)
  have h₂ : (4:ℝ) ≤ |(total c : ℝ)| := by exact_mod_cast ht
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h₂ 2
  rw [sq_abs] at h₃
  unfold base rho beta
  linarith

end Path
end PrimeBounds
