import TensorFrontier.Cycle

/-!
# Finding opposite intervals by a discrete crossing

Move two indices together, keeping their separation m+1. The sign of
the coordinate difference changes. Monotonicity of each chain is not
needed, even at ties.
-/
noncomputable section
namespace TensorFrontier.Polygon
variable {m r : ℕ}

private theorem transition (f : ℕ → ℝ) {a b : ℕ} (hab : a < b)
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i ≤ 0 ∧ 0 ≤ f (i+1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases le_or_gt (f b) 0 with h|h
    · exact ⟨b,by omega,by omega,h,hb⟩
    obtain ⟨i,l,u,v,w⟩ := ih (by
      have : a ≠ b := fun e => by subst a; exact h.not_ge ha
      omega) h.le
    exact ⟨i,l,by omega,v,w⟩

theorem crossing (f : ℕ → ℝ) (hr : 0 < r) (hr' : r < 2*m+1)
    (h0 : f 0 = 0) (hn : f (2*m+1) = 0) (h1 : f r = 1)
    (lo : ∀ j, 0 ≤ f j) (hi : ∀ j, f j ≤ 1) :
    ∃ i, i < r ∧ r ≤ i+m+1 ∧ i+m+2 ≤ 2*m+1 ∧
      f i ≤ f (i+m+1) ∧ f (i+m+2) ≤ f (i+1) := by
  let a := r-(m+1)
  let b := min r m
  have hab : a < b := by unfold a b; omega
  let F := fun i => f i - f (i+m+1)
  have ha : F a ≤ 0 := by
    dsimp [F,a]
    rcases le_total r (m+1) with h|h
    · rw [Nat.sub_eq_zero_of_le h,h0]; exact sub_nonpos.mpr (lo _)
    rw [show r-(m+1)+m+1 = r by omega,h1]
    exact sub_nonpos.mpr (hi _)
  have hb : 0 ≤ F b := by
    dsimp [F,b]
    rcases le_total r m with h|h
    · rw [min_eq_left h,h1]; exact sub_nonneg.mpr (hi _)
    rw [min_eq_right h,show m+m+1=2*m+1 by omega,hn]
    exact sub_nonneg.mpr (lo _)
  obtain ⟨i,hl,hu,hf,hg⟩ := transition F hab ha hb
  unfold a at hl
  unfold b at hu
  refine ⟨i,by omega,by omega,by omega,sub_nonpos.mp hf,?_⟩
  rw [show i+m+2 = i+1+m+1 by omega]
  exact sub_nonneg.mp hg

variable {X : Type*} [MetricSpace X] {P : Seq X}

/-- The two ends of the opposite side can also serve as candidates. -/
theorem Strict.opposite (h : Strict P m) (hn : Period P (2*m+1)) (i : ℕ) :
    dist (P (i+m)) (P (i+(m+1))) <
      min (dist (P i) (P (i+m))) (dist (P i) (P (i+(m+1)))) := by
  have h1 := h i m (by omega)
  have h2 := h (i+m) 1 (by omega)
  rw [show i+m+(m+1) = i+(2*m+1) by omega,hn,add_assoc,
     dist_comm (P (i+m)) (P i)] at h2
  rw [dist_comm (P (i+(m+1))) (P (i+m))] at h1
  rw [min_lt_iff] at h1 h2
  rcases h1 with a|a <;> rcases h2 with b|b <;>
    rw [lt_min_iff] <;> constructor <;> linarith

theorem Strict.around (h : Strict P m) {i j : ℕ} (h0 : i ≤ j) (h1 : j ≤ i+m+1) :
    min (dist (P j) (P i)) (dist (P j) (P (i+m+1))) < dist (P i) (P (i+m+1)) := by
  have e := h i (j-i) (by omega)
  rw [Nat.add_sub_of_le h0,← add_assoc,dist_comm (P i) (P j),
    dist_comm (P (i+m+1)) (P j)] at e
  exact e

end TensorFrontier.Polygon
