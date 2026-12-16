import PrimeBounds.Scales
import PrimeBounds.AlternatingBound

/-! # An upper bound on the logarithm of the label count -/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit Circuit.Solve Filter
variable {k : ℕ}
namespace Sizes

variable {n s : ℕ}

theorem Large.positive (h : Large n) : 0 < (n:ℝ) := by
  have := h.size
  exact_mod_cast (show 0 < n by omega)

theorem Large.height_bound (h : Large n) :
    0 < height n ∧ (height n:ℝ) ≤ 14 * lg (lg n) ∧ 4 * (height n:ℝ) ≤ lg n ∧
    4096 * lg n ≤ (2:ℝ)^height n := by
  have hy := h.second
  have hx := h.scale
  have hu : (height n:ℝ) ≤ 14 * lg (lg n) := by
    unfold height
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ lg (lg n))]
  refine ⟨by unfold height; omega,hu,?_,?_⟩
  · linarith [(power_bounds hy).1,h.gap]
  · rw [height,pow_add]
    have he : lg n ≤ (2:ℝ)^⌈lg (lg n)⌉₊ := by
      rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
      exact Nat.le_ceil _
    linarith

def Affordable (n s : ℕ) := (s:ℝ) ≤ (n:ℝ)^2 * lg n

theorem width_small (h : Large n) (ha : Affordable n s) :
    width (edges n s) ≤ 2048 * lg n := by
  have hn := h.positive
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
  have hh := width_bound h.size s
  have hx := h.scale
  unfold Affordable at ha
  linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (n:ℝ))]

theorem Large.room_left (h : Large n) (ha : Affordable n s) :
    2*width (edges n s) ≤ (2:ℝ)^height n ∧ 4*(2*edges n s+2) ≤ n := by
  have hh := width_small h ha
  refine ⟨by linarith [h.height_bound.2.2.2],?_⟩
  have : 4*width (edges n s) ≤ (n:ℝ) := by linarith [h.room]
  unfold width at this
  exact_mod_cast this

def allowance (n : ℕ) := 2*lg n + height n

theorem label_limit (h : Large n) (ha : Affordable n s) {H : Type} [Fintype H] [Nonempty H]
    (hh : Fintype.card H ≤ 12*s + 4*n) : fee H ≤ allowance n := by
  have hn := h.positive
  have hp : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : 1 ≤ (n:ℝ) := by have := h.size; exact_mod_cast (by omega : 1 ≤ n)
  have he : (Fintype.card H : ℝ) ≤ 12*s + 4*(n:ℝ) := by exact_mod_cast hh
  have bound : (Fintype.card H : ℝ) ≤ (n:ℝ)^2 * 2^height n := by
    have h₁ := mul_le_mul_of_nonneg_left h.height_bound.2.2.2 (sq_nonneg (n:ℝ))
    have h₂ := mul_le_mul_of_nonneg_right h.scale (sq_nonneg (n:ℝ))
    unfold Affordable at ha
    nlinarith
  apply le_trans (Real.logb_le_logb_of_le (by norm_num) hp bound)
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow]
  norm_num [lg,allowance]

end Sizes

end Path
end PrimeBounds
