import TensorFrontier.Dyadic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From real exponential bounds to an integer bit budget

This accounts for both the base of the logarithm and rounding.
-/
noncomputable section
open Finset OAI OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom

variable {H L J M n p q h t : ℕ}

open Filter Real

private theorem cast_top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N,hN⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.trans (Nat.cast_le.mpr hn)

theorem polynomial_exp {f : ℕ → ℕ} (hp : PolynomiallyBounded f) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ exp ((n : ℝ)^r) := by
  obtain ⟨b,N,h⟩ := absorb hp
  have est := (isLittleO_log_rpow_atTop hr).bound
    (c := ((b : ℝ)+1)⁻¹) (by positivity)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,
      cast_top.eventually est] with n hn pos small
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast pos
  have nn : (0:ℝ) < n := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hn'), Real.norm_of_nonneg
    (Real.rpow_nonneg nn.le _), inv_mul_eq_div] at small
  have le := (le_div_iff₀ (by positivity : (0:ℝ) < b+1)).mp small
  apply (show (f n : ℝ) ≤ (n : ℝ)^b by exact_mod_cast h n hn).trans
  rw [← log_le_iff_le_exp (by positivity),Real.log_pow]
  nlinarith [Real.log_nonneg hn']

theorem bit_budget {r : ℝ} (hr : 0 < r) (lt : r < 1/2) :
    ∃ L ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (h : ℝ) ≤ exp ((n : ℝ)^r) → Short h L n := by
  have a : 0 < 1 - 2*r := by linarith
  obtain ⟨L,hl⟩ := exists_nat_gt (1 / (1 - 2*r))
  have e := (div_lt_iff₀ a).mp hl
  have pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (fun eq => by norm_num [eq] at e)
  let u := (↑(L-1) : ℝ) - r*(↑(2*L) : ℝ)
  have hu : 0 < u := by
    unfold u
    rw [Nat.cast_sub pos]
    push_cast
    linarith
  let c := 1 / log 2 + 1
  have lg : 0 < log 2 := log_pos (by norm_num)
  have tc := (tendsto_rpow_atTop hu).comp cast_top
  refine ⟨L,pos,?_⟩
  filter_upwards [eventually_ge_atTop 1,tc.eventually_ge_atTop (c^(2*L))] with n hn big h bound
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nn : (0:ℝ) < n := by linarith
  change c^(2*L) ≤ (n : ℝ)^u at big
  let y := (n : ℝ)^r
  let t := ⌈y / log 2⌉₊
  have hy : 1 ≤ y := one_le_rpow hn' hr.le
  refine ⟨t,?_,?_⟩
  · have bot : y ≤ t * log 2 := (div_le_iff₀ lg).mp (Nat.le_ceil _)
    have expbound : exp y ≤ (2 : ℝ)^t := by
      rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^t), exp_le_exp,Real.log_pow]
      exact bot
    exact_mod_cast bound.trans expbound
  · have top : (t : ℝ) ≤ c*y := by
      apply (Nat.ceil_lt_add_one (a := y / log 2) (by positivity)).le.trans
      unfold c
      rw [add_mul,one_mul,one_div,inv_mul_eq_div]
      exact add_le_add_right hy _
    have le : (t : ℝ)^(2*L) ≤ (n : ℝ)^(L-1) := by
      calc
        _ ≤ (c*y)^(2*L) := pow_le_pow_left₀ (by positivity) top _
        _ = c^(2*L) * (n : ℝ)^(r * (↑(2*L) : ℝ)) := by
          rw [mul_pow,Real.rpow_mul_natCast nn.le]
        _ ≤ (n : ℝ)^u * (n : ℝ)^(r * (↑(2*L) : ℝ)) :=
          mul_le_mul_of_nonneg_right big (by positivity)
        _ = _ := by rw [← Real.rpow_add nn,sub_add_cancel,Real.rpow_natCast]
    exact_mod_cast le

end TensorFrontier.Hom
