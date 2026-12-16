import PrimeBounds.Scores
import PrimeBounds.Live

/-! # Quantitative margins for a failing A test and for a nonadjacent pair -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}

theorem small_direction (q : ℕ) {s t : Finset (End k)} (h : Separate s t)
    {c : Count k} (ne : c ≠ 0) (ht : total c = -2 ∨ total c = 0 ∨ total c = 2) :
    Direction q s c (1+1/40) ∨ Direction q t (-c) (1+1/40) := by
  by_cases he : (1+1/40 : ℝ)^2 ≤ base c
  · exact .inl (normalize (by norm_num) (he.trans (score_base ..)))
  push Not at he
  have hs : (|total c|:ℝ) ≤ (squareSum c : ℝ) := by exact_mod_cast squareSum_ge c
  unfold base rho beta at he
  have h0 : total c = 0 := by
    rcases ht with ht|ht|ht
    · rw [ht] at he hs; norm_num at he hs; linarith
    · exact ht
    · rw [ht] at he hs; norm_num at he hs; linarith
  rw [h0] at he
  norm_num at he
  have hh : squareSum c < 4 := by
    exact_mod_cast (show (squareSum c : ℝ) < 4 by linarith)
  have bb : 2 * beta ≤ base c := by
    have h₂ : (2:ℝ) ≤ squareSum c := by exact_mod_cast two_units h0 ne
    rw [base,h0]
    simp only [Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,zero_add]
    nlinarith [beta_pos]
  have hv : 2 - 2*rho ≤ ‖V q c‖^2 := by
    obtain ⟨i,j,hij,eq⟩ := short_count h0 ne hh
    rw [eq,V_sub,V_delta,V_delta,norm_sub_sq_real,norm_vertex,norm_vertex]
    linarith [vertex_bound (q:=q) hij]
  have together := scores_together q h c
  by_cases h₁ : (1+1/40 : ℝ)^2 ≤ score q s c
  · exact .inl (normalize (by norm_num) h₁)
  right
  apply normalize (by norm_num)
  unfold beta at bb
  unfold rho at hv
  linarith

theorem cross_direction (q : ℕ) {s : Finset (End k)} {i : Vertex k} {j : Edge k}
    (hl : i ≠ j.castSucc) (hr : i ≠ j.succ)
    (h : s = toes (A i) ∪ toes (B j)) : Direction q s (mass s) (2+1/25) := by
  subst s
  have hd : Disjoint (toes (A i)) (toes (B j)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨(_|l),b⟩ h₁ h₂
    · simp at h₁
    simp at h₁
    simp [h₁] at h₂
  rw [mass_union hd,mass_A,mass_B]
  have hg : Tangent (toes (A i) ∪ toes (B j))
      (V q (delta i + delta i + (-delta j.castSucc - delta j.succ))) := by
    intro l b hm
    simp at hm
    subst l
    simp [wall_other hl hr]
  apply normalize (by norm_num)
  rw [score,clip_fixed hg]
  simp only [V_add,V_delta,V_neg,sub_eq_add_neg,norm_add_sq_real,norm_neg,
    norm_vertex,inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,
    real_inner_self_eq_norm_sq,vertex_neighbors]
  have h₁ := vertex_bound (q:=q) hl
  have h₂ := vertex_bound (q:=q) hr
  unfold rho at *
  unfold amp
  linarith

end Path
end PrimeBounds
