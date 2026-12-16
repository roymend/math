import PrimeBounds.Blocks
/-! # Logarithmic scales -/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit Circuit.Solve Filter
variable {k : ℕ}
namespace Sizes

variable {n s : ℕ}

def lg (x : ℝ) := Real.logb 2 x
def power (y : ℝ) := y * Real.sqrt y
def height (n : ℕ) := ⌈lg (lg n)⌉₊ + 12

theorem cube (x : ℝ) (hp : 0 < x) (h : 0 ≤ lg x) : (lg x)^3 ≤ 216*x := by
  have hc : lg x / 6 ≤ Real.exp (Real.log x / 3) := by
    have he : lg x * Real.log 2 = Real.log x :=
      div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))
    have hb := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2) h
    linarith [Real.add_one_le_exp (Real.log x / 3)]
  have hd := pow_le_pow_left₀ (by positivity) hc 3
  rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*(Real.log x / 3) = Real.log x by push_cast; ring,
    Real.exp_log hp] at hd
  linarith

theorem power_bounds {y : ℝ} (hy : 1 ≤ y) : y ≤ power y ∧ power y ≤ y^2 := by
  have hp : 0 ≤ y := by linarith
  have h₁ : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have h₂ : Real.sqrt y ≤ y := by
    apply le_of_sq_le_sq _ hp
    rw [Real.sq_sqrt hp]
    nlinarith
  rw [sq]
  exact ⟨le_mul_of_one_le_right hp h₁,mul_le_mul_of_nonneg_left h₂ hp⟩

structure Large (n : ℕ) : Prop where
  size : 100 ≤ n
  scale : 1 ≤ lg n
  second : 1 ≤ lg (lg n)
  room : 8192 * lg n ≤ (n : ℝ)
  gap : 2*10^15 * power (lg (lg n)) ≤ lg n

theorem eventually_large : ∀ᶠ n : ℕ in atTop, Large n := by
  have hl := Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)
  have hx : Tendsto (fun n : ℕ => lg n) atTop atTop := hl.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => lg (lg n)) atTop atTop := hl.comp hx
  filter_upwards [eventually_ge_atTop 100,hx.eventually (eventually_ge_atTop 2000),
    hy.eventually (eventually_ge_atTop (10^18))] with n hn hx hy
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hu : 1 ≤ lg (lg n) := by linarith
  refine ⟨hn,by linarith,hu,?_,?_⟩
  · have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2000) hx 2
    have hh : 0 ≤ lg n := by linarith
    linarith [mul_le_mul_of_nonneg_right hm hh,cube n hp hh]
  · have he := (power_bounds hu).2
    have hh := mul_le_mul_of_nonneg_right hy (sq_nonneg (lg (lg n)))
    linarith [cube (lg n) (by linarith) (by linarith),sq_nonneg (lg (lg n))]

end Sizes

end Path
end PrimeBounds
