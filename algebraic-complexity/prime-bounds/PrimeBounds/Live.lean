import PrimeBounds.Mass

/-! # The prefixes which have not yet stopped -/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit.Solve
variable {k : ℕ}

@[simp] theorem not_AB (i : Vertex k) (j : Edge k) : A i ≠ B j := by simp [A,B]
@[simp] theorem not_BA (j : Edge k) (i : Vertex k) : B j ≠ A i := (not_AB _ _).symm
@[simp] theorem eq_BB (j l : Edge k) : B j = B l ↔ j = l := by simp [B]

inductive Live : Finset (Slot k) → Prop where
  | start : Live ∅
  | early (j : Edge k) : Live (insert (B j) ∅)
  | afterA (r : Vertex k) : Live (post r)
  | one (r : Vertex k) (j : Edge k) : r.val ≤ j.val → Live (insert (B j) (post r))
  | two (r : Vertex k) (j l : Edge k) : r.val ≤ j.val → r.val ≤ l.val → l ≠ j →
      Live (insert (B l) (insert (B j) (post r)))

@[simp] theorem mass_start : mass (front (∅ : Finset (Slot k))) = -delta 0 := by
  simpa using mass_pre (0 : Vertex k)

variable {P : Finset (Slot k)}

theorem Live.level (h : Live P) : let t := total (mass (front P))
    t = -3 ∨ t = -1 ∨ t = 1 := by
  cases h with
  | start => simp
  | early j => rw [mass_more (by simp),mass_start,mass_B]; simp
  | afterA r => simp
  | one r j hj =>
    rw [mass_more (by simp [hj.not_gt]),mass_post,mass_B]
    simp
  | two r j l hj hl ne =>
    rw [mass_more (by simp [ne,hl.not_gt]),mass_more (by simp [hj.not_gt]),mass_post,mass_B,mass_B]
    norm_num

/-- A vanishing A test forces the prefix and the next A to be correct. -/
theorem Live.correct (h : Live P) {i : Vertex k} (hi : A i ∉ P)
    (e : mass (front P) + delta i = 0) : P = pre i := by
  have ez := congrArg total e
  cases h with
  | start =>
    rw [mass_start] at e
    have := delta_inj (neg_add_eq_zero.mp e)
    subst i
    exact pre_zero.symm
  | early j =>
    rw [mass_more (by simp),mass_start,mass_B] at ez
    norm_num at ez
  | afterA r =>
    norm_num at ez
  | one r j hj =>
    rw [mass_more (by simp [hj.not_gt]),mass_post,mass_B] at e
    have hr : r = j.castSucc := by
      by_contra hn
      have h' : r ≠ j.succ := by rintro rfl; simp at hj
      have hne : r ≠ i := by rintro rfl; simp at hi
      have he := congrFun e r
      simp [delta,hn,h',hne] at he
    subst r
    have he : delta i = delta j.succ := by
      rw [← add_left_cancel_iff (a:=delta j.castSucc + (-delta j.castSucc - delta j.succ)),e]
      abel
    rw [delta_inj he,post_insert]
  | two r j l hj hl ne =>
    rw [mass_more (by simp [ne,hl.not_gt]),mass_more (by simp [hj.not_gt]),mass_post,
      mass_B,mass_B] at ez
    norm_num at ez

end Path
end PrimeBounds
