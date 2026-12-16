import TensorFrontier.CutPromise

/-!
# Transferring any constant source gap

If c is the offset per input vertex and the ratio in the cut promise
is at least 1 + 4r, a sufficient relative tolerance is r/(c+1). We
take r from a sequence of rational constants tending to zero.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness

variable {n : ℕ} {p : Parameter} {c u a : ℝ} {b : Bool}

def step (k : ℕ) : ℝ := 1 / (4 * ((k:ℝ)+1))

theorem step_bounds (k : ℕ) : 0 < step k ∧ step k ≤ 1/4 := by
  unfold step
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) k])⟩

theorem small_step {R : ℝ} (h : 1 < R) : ∃ k, 1 + 4*step k ≤ R := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((R-1)⁻¹)
  refine ⟨k,?_⟩
  have pos : 0 < R-1 := by linarith
  have hi := (inv_lt_iff_one_lt_mul₀ pos).mp hk
  have id : 4*step k = 1/((k:ℝ)+1) := by unfold step; field_simp
  rw [id,← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [hi,pos]

def trial (k : ℕ) (c : ℝ) (n : ℕ) (a low : ℝ) :=
  (1+step k) * low < a - c*n

def slack (k : ℕ) (c : ℝ) := step k / (c+1)

theorem slack_pos (k : ℕ) (hc : 0 ≤ c) : 0 < slack k c :=
  div_pos (step_bounds k).1 (by linarith)

theorem preserved (k : ℕ) (hc : 0 ≤ c) (hu : (n:ℝ) ≤ u)
    (gap : if b then (1+4*step k) * low p ≤ u else u ≤ low p) :
    Robust (trial k c) n p (slack k c) (c*n + u) b := by
  have pu := (Nat.cast_nonneg n).trans hu
  have r := step_bounds k
  have m : 0 < 1-step k := by linarith only [r.2]
  have sep : 1 + step k < (1 - step k)*(1 + 4*step k) := by
    nlinarith only [r.1,mul_le_mul_of_nonneg_right r.2 r.1.le]
  refine ⟨add_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) pu,?_⟩
  intro a ha
  have le : c*n + u ≤ (c+1)*u := by
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hu hc) le_rfl
  have abs : |a - (c*n + u)| ≤ step k * u := by
    refine (ha.trans (mul_le_mul_of_nonneg_left le (slack_pos k hc).le)).trans_eq ?_
    rw [slack,← mul_assoc,div_mul_cancel₀ _ (by linarith)]
  obtain ⟨l,rh⟩ := abs_le.mp abs
  unfold trial
  cases b
  · simp at gap ⊢
    have a₁ := mul_le_mul_of_nonneg_left gap r.1.le
    linarith only [gap,rh,a₁]
  · simp at gap ⊢
    have a₁ := mul_le_mul_of_nonneg_left gap m.le
    have a₂ := mul_lt_mul_of_pos_right sep (low_pos p)
    linarith only [l,a₁,a₂]

def FixedSource (k : ℕ) : Problem (Symbol (Fin 3)) := fun w ans =>
  ∃ (n : ℕ) (p : Parameter) (G : Network (Fin n)), 0 < n ∧
    w = encode p (matrix G) ∧
    (if ans then (1+4*step k) * low p ≤ G.maxCut else G.maxCut ≤ low p)

theorem fixed_disjoint (k : ℕ) : DisjointAnswers (FixedSource k) := by
  rintro w b c ⟨n,p,G,_,e,h⟩ ⟨m,q,H,_,f,j⟩
  obtain ⟨rfl,rfl⟩ := matching (e.symm.trans f)
  have eq := matrix_inj _ _ (matching_data (e.symm.trans f))
  subst H
  have sep : low p < (1+4*step k)*low p := by
    nlinarith only [mul_pos (step_bounds k).1 (low_pos p)]
  cases b <;> cases c <;> first | rfl | simp only [Bool.false_eq_true,↓reduceIte] at h j
  · exact (sep.not_ge (j.trans h)).elim
  · exact (sep.not_ge (h.trans j)).elim

end TensorFrontier.Cubic.Hardness
