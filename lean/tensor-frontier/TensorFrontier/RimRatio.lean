import TensorFrontier.RimBinom

/-!
# Comparing the number of descriptions with the number of images

For d ≥ 100 a code of length p < d has two spare powers in the
matching constraint. Put q = p + 2. These two powers make the sum
of the geometric majorant strictly less than one.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

variable {d p q : ℕ}

private theorem step (hd : 100 ≤ d) (hp : p ≤ d) :
    32 * (38*d).choose p ≤ (38*d).choose (p+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p)
  rw [Nat.choose_succ_right_eq, mul_assoc, mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem two_up (hd : 100 ≤ d) (hp : p < d) :
    1024 * (38*d).choose p ≤ (38*d).choose (p+2) := by
  have one := step hd hp.le
  have two := step hd hp
  linarith

private theorem bases (hd : 100 ≤ d) (lo : 2 ≤ q) (hi : q ≤ d+1) :
    5 * (d:ℝ) / q ≤
      2 * ((12*d+1-3*q : ℕ):ℝ) / (((3*q:ℕ):ℝ)+1) := by
  have D : (100:ℝ) ≤ d := by exact_mod_cast hd
  have Q : (2:ℝ) ≤ q := by exact_mod_cast lo
  have U : (q:ℝ) ≤ d+1 := by exact_mod_cast hi
  rw [Nat.cast_sub (by omega)]
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr U) (show (0:ℝ) ≤ q by linarith),
    mul_nonneg (show (0:ℝ) ≤ 3*d-4 by linarith) (sub_nonneg.mpr Q),D]

private theorem compare_bases (hd : 100 ≤ d) (lo : 2 ≤ q) (hi : q ≤ d+1) :
    3 * ((38*d:ℕ):ℝ) / q ≤ (19/20) * (5 * (d:ℝ) / q)^3 := by
  have D : (100:ℝ) ≤ d := by exact_mod_cast hd
  have Q : (2:ℝ) ≤ q := by exact_mod_cast lo
  have U : (q:ℝ) ≤ d+1 := by exact_mod_cast hi
  have t : (q:ℝ)^2 ≤ (101/100*d)^2 := by gcongr; linarith
  have h : (114:ℝ) * q^2 ≤ 19/20 * 125 * d^2 := by nlinarith [sq_nonneg (d:ℝ)]
  push_cast
  field_simp
  nlinarith only [h]

theorem shifted (hd : 100 ≤ d) (lo : 2 ≤ q) (hi : q ≤ d+1) :
    ((38*d).choose q : ℝ) ≤
      (19/20)^q * ((12*d).choose (3*q) : ℝ) := by
  have ul := small_choose (38*d) q (by omega)
  have ll := big_choose (12*d) (3*q)
  have l := pow_le_pow_left₀ (by positivity) (bases hd lo hi) (3*q)
  refine ul.trans ?_
  refine (pow_le_pow_left₀ (by positivity) (compare_bases hd lo hi) q).trans ?_
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (l.trans ll) (by positivity)

theorem ratio (hd : 100 ≤ d) (hp : p < d) :
    2 * ((38*d).choose p : ℝ) ≤
      (1/512) * (19/20)^p * ((12*d).choose (3*(p+2)) : ℝ) := by
  have h : 1024 * ((38*d).choose p : ℝ) ≤ ((38*d).choose (p+2) : ℝ) := by
    exact_mod_cast two_up hd hp
  have r := h.trans (shifted hd (by omega) (by omega))
  rw [pow_add] at r
  have t : 0 ≤ ((19/20:ℝ)^p) * ((12*d).choose (3*(p+2)) : ℝ) := by positivity
  linarith only [r,t]

end TensorFrontier.Cubic.Parity.Amp
