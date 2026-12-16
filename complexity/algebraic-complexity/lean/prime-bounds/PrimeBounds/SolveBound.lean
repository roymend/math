import PrimeBounds.Balance

/-!
# Superquadratic lower bound for a single solution coordinate

Uniform constants, for every size satisfying the eventual predicate Large.
The size counts nonscalar multiplications and divisions only.
-/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit Circuit.Solve Filter
variable {k : ℕ}
namespace Sizes

variable {n s : ℕ}

def lower (n : ℕ) := (n:ℝ)^2 * lg n / power (lg (lg n))

theorem conclude (h : Large n)
    (h₁ : Affordable n s → lg n ≤ 10^14 * width (edges n s) * power (lg (lg n))) :
    lower n ≤ 10^18 * s := by
  have hp : 1 ≤ power (lg (lg n)) := h.second.trans (power_bounds h.second).1
  rw [lower,div_le_iff₀ (by linarith)]
  have hs : (s:ℝ) ≤ s * power (lg (lg n)) := le_mul_of_one_le_right (by positivity) hp
  by_cases hc : Affordable n s
  · have hw := mul_le_mul_of_nonneg_right (width_bound h.size s) (by linarith : 0 ≤ power (lg (lg n)))
    have he := mul_le_mul_of_nonneg_left (h₁ hc) (sq_nonneg (n:ℝ))
    have hg := mul_le_mul_of_nonneg_left h.gap (sq_nonneg (n:ℝ))
    linarith
  · unfold Affordable at hc
    linarith

end Sizes
open Sizes

variable {K N : Type} [Field K] [Fintype N] [DecidableEq N]

theorem solve_bound (fl : Flats (Over K N)) (hn : Large (Fintype.card N))
    {s : ℕ} {T : Set (FieldOf K N)}
    (r : Run (still K (Data N)) (start K (Data N)) s T)
    {x : N → FieldOf K N} (hx : Solves x) (i : N) (hi : x i ∈ T) :
    lower (Fintype.card N) ≤ 10^18 * s := by
  apply conclude hn
  intro ha
  let n := Fintype.card N
  let k := edges n s
  let m := block n k
  obtain ⟨hc,hb,_⟩ := capacity_bounds hn.size
  obtain ⟨H,hH,hh,ex⟩ := word_bound hc hb (fits n k) (covered hn.size s) r hx i hi
  have hm : Nonempty (Fin m) := ⟨⟨0,(block_price hn ha).1⟩⟩
  have hh' : Nonempty H := labels_exist ex
  exact priced hn ha (alternating_bound fl (edges_pos n s) hn.height_bound.1
    (hn.room_left ha).1 (label_limit hn ha hh) (block_price hn ha).2.1 ex)

end Path
end PrimeBounds
