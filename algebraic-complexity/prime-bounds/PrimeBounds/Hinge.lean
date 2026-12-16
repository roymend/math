import PrimeBounds.Radius
import Mathlib.Analysis.Real.Pi.Bounds
/-! # Explicit finite-dimensional bounds for the two applications -/
noncomputable section
open OAI.LinearAlgebra.SpectralBooks
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace PrimeBounds
namespace Radius


abbrev c := Real.sqrt (2*Real.pi)

theorem c_pos : 0 < c := by unfold c; positivity
theorem c_le : c ≤ 3 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · linarith [Real.pi_lt_d2]

theorem small_tip {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    c * spineHinge (2*n) a ≤ a * ((1 + a⁻¹ ^ 2)^n)⁻¹ := by
  have hn' : 0 < 2*n := by omega
  rw [spineHinge_eq hn' ha]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (chiMean_pos hn').le (studentTail_nonneg _ _))) c_pos.le)
  rw [show -((2*n:ℕ) : ℝ)/2 = -(n:ℝ) by push_cast; ring,
    Real.rpow_neg (by positivity),Real.rpow_natCast]
  change c * (a * c⁻¹ * _) ≤ _
  rw [← mul_assoc,mul_left_comm c a, mul_inv_cancel₀ c_pos.ne',mul_one]

theorem middle_tip : c * spineHinge 64 2 ≤ 2/1250 := by
  apply (small_tip (n:=32) (by norm_num) (a:=2) (by norm_num)).trans
  norm_num

theorem decay {r : ℝ} (hr : r ≤ 1/100) (hpos : 0 < r) :
    ((1 + r ^ 2)^32)⁻¹ ≤ 1 - 30*r^2 := by
  have h := one_add_mul_le_pow (a:=r^2) (by nlinarith) 32
  norm_num at h
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have hr' : r^2 ≤ 1/10000 := by nlinarith
  have h0 : 0 ≤ 1 - 30*r^2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h h0, mul_le_mul_of_nonneg_right hr' (sq_nonneg r)]

theorem large_tips {r : ℝ} (hr : r ≤ 1/100) (hpos : 0 < r) :
    r*c * (chiMean 64 + 2 * spineHinge 64 (1/r)) ≤ 2 + 68*r^2 := by
  have hi := student_lower (n:=64+1) (by norm_num) hpos.le
  have hm := mean_mul (n:=64) (by norm_num)
  norm_num at hm
  have hu : r*c * spineHinge 64 (1/r) ≤
      (1-30*r^2) - r*c*(chiMean 64 * (1/2-r*c⁻¹*chiMean 65)) := by
    rw [spineHinge_eq (by norm_num) (by positivity),mul_sub]
    apply sub_le_sub
    · rw [one_div, inv_inv,show -(↑(64:ℕ):ℝ)/2 = -(↑(32:ℕ):ℝ) by norm_num,
        Real.rpow_neg (by positivity),Real.rpow_natCast]
      rw [← mul_assoc]
      have h : r*c * (r⁻¹*c⁻¹) = 1 := by have := c_pos; field_simp
      change r*c * (r⁻¹*c⁻¹) * _ ≤ _
      rw [h,one_mul]
      exact decay hr hpos
    · rw [one_div r,div_inv_eq_mul]
      rw [← Nat.cast_add_one]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hi (chiMean_pos (by norm_num)).le) (mul_pos hpos c_pos).le
  have he : r*c*(chiMean 64 * (1/2-r*c⁻¹*chiMean 65)) =
      r*c*chiMean 64/2 - r^2 * 64 := by
    conv_rhs => rhs; rhs; rw [← hm]
    have := c_pos
    field_simp
  rw [he] at hu
  linarith

theorem three_tips {s : ℝ} (hs : s ≤ 1/50) (hp : 0 < s) :
    (s/2)*c * (chiMean 64 + (spineHinge 64 (1/(s/2)) +
      (spineHinge 64 (1/(s/2)) + spineHinge 64 2))) ≤ 2 + 17*s^2 + s/1250 := by
  linarith [large_tips (r:=s/2) (by linarith) (by positivity),
    mul_le_mul_of_nonneg_left middle_tip hp.le]

theorem unit_tips {I : Type} [Fintype I] {n : ℕ} (hn : 0 < n) :
    c * (chiMean (2*n) + ∑ _ : I, spineHinge (2*n) 1) ≤
      3 * Real.sqrt (2*n) + Fintype.card I * ((2:ℝ)^n)⁻¹ := by
  have h := small_tip hn (a:=1) (by norm_num)
  rw [inv_one,one_pow,one_mul,show (1:ℝ)+1=2 by norm_num] at h
  rw [mul_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm c]
  apply add_le_add
  · have hh := mul_le_mul c_le (mean_le (n:=2*n) (by omega))
      (chiMean_pos (by omega)).le (by norm_num)
    push_cast at hh
    exact hh
  · exact mul_le_mul_of_nonneg_left h (by positivity)

end Radius
end PrimeBounds
