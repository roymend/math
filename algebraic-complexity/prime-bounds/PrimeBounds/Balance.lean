import PrimeBounds.Budget
/-!
# Balancing the label and cut terms against the geometric saving
-/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit Circuit.Solve Filter
variable {k : ℕ}
namespace Sizes

variable {n s : ℕ}

theorem block_price (h : Large n) (ha : Affordable n s) :
    let m := block n (edges n s)
    0 < m ∧ 2*fee (Fin m) ≤ allowance n ∧
      lg n/2 ≤ fee (Fin m) ∧ allowance n - 2*fee (Fin m) ≤ 5 * (height n:ℝ) := by
  let m := block n (edges n s)
  obtain ⟨hp,hs,ht⟩ := block_bounds (h.room_left ha).2
  have hm : 0 < (m:ℝ) := by exact_mod_cast hp
  have lo : (n:ℝ) ≤ 2 * 2^height n * (m:ℝ) := by
    have he : (n:ℝ) ≤ 4*width (edges n s) * (m:ℝ) := by
      unfold width
      exact_mod_cast ht
    apply he.trans
    exact mul_le_mul_of_nonneg_right (by linarith [(h.room_left ha).1]) hm.le
  have he : lg n ≤ 1 + (height n : ℝ) + lg m := by
    have he' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) h.positive lo
    rw [Real.logb_mul (by positivity) hm.ne',Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow] at he'
    simpa [lg] using he'
  have hu : lg m ≤ lg n := Real.logb_le_logb_of_le (by norm_num) hm (by exact_mod_cast hs)
  have hh : 1 ≤ (height n:ℝ) := by exact_mod_cast h.height_bound.1
  have h₀ := h.height_bound.2.2.1
  change 0 < m ∧ _
  refine ⟨hp,?_⟩
  simp only [fee,Fintype.card_fin,allowance]
  unfold lg at *
  constructor <;> [linarith; constructor <;> linarith]

theorem errors (h : Large n) :
    3 * (5 * (height n:ℝ)) + (3 * Real.sqrt (2 * height n) + 1)*(4 * height n) ≤
      5000 * power (lg (lg n)) := by
  let y := lg (lg n)
  have hy : 1 ≤ y := h.second
  have hp : 0 ≤ y := by linarith
  have hs : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have hu : (height n:ℝ) ≤ 14*y := h.height_bound.2.1
  have hm : Real.sqrt (2 * height n) ≤ 6 * Real.sqrt y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hp]
    linarith
  have he : (3 * Real.sqrt (2 * height n) + 1)*(4 * height n) ≤
      19*Real.sqrt y*(4*(14*y)) := by
    have : 3 * Real.sqrt (2 * height n) + 1 ≤ 19 * Real.sqrt y := by linarith
    gcongr
  change _ ≤ 5000 * power y
  unfold power
  linarith [mul_le_mul_of_nonneg_left hs hp]

theorem priced (h : Large n) (ha : Affordable n s)
    (hc : let m := block n (edges n s)
          gain (edges n s) * fee (Fin m) ≤ 3*(allowance n-2*fee (Fin m)) +
            (3*Real.sqrt (2*height n)+1)*(4*height n)) :
    lg n ≤ 10^14 * width (edges n s) * power (lg (lg n)) := by
  have b := block_price h ha
  have p := width_pos (edges n s)
  let m := block n (edges n s)
  have h₁ : gain (edges n s) * fee (Fin m) ≤ 5000 * power (lg (lg n)) := by
    apply hc.trans
    apply le_trans _ (errors h)
    exact add_le_add (mul_le_mul_of_nonneg_left b.2.2.2 (by norm_num)) le_rfl
  unfold gain at h₁
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at h₁
  have h₂ : lg n/2 ≤ fee (Fin m) := b.2.2.1
  linarith

end Sizes

end Path
end PrimeBounds
