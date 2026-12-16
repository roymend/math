import TensorFrontier.RimMatching
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary estimates for the wheel union bound

We bound k! from above by pairing i with k+1-i. The upper bound
for the binomial coefficient uses just the kth term of exp(k).
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

theorem near_edge {k j n : ℕ} (l : k ≤ j) (r : k+j ≤ n) :
    n.choose k ≤ n.choose j := by
  have mono (b : ℕ) (lo : k ≤ b) (hi : b ≤ n/2) : n.choose k ≤ n.choose b := by
    induction b,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ a _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hi)
  by_cases h : j ≤ n/2
  · exact mono _ l h
  · rw [← Nat.choose_symm (show j ≤ n by omega)]
    exact mono _ (by omega) (by omega)

theorem small_factorial (k : ℕ) :
    (k.factorial : ℝ) ≤ (((k:ℝ)+1) / 2)^k := by
  let f (i : ℕ) := (i:ℝ)+1
  have pair (i : ℕ) (hi : i ∈ range k) :
      f i * f (k-1-i) ≤ (((k:ℝ)+1) / 2)^2 := by
    have m := mem_range.mp hi
    unfold f
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    nlinarith [sq_nonneg (2*(i:ℝ)+1-k)]
  have h := Finset.prod_le_prod₀ (s := range k) (g := fun _ => (((k:ℝ)+1)/2)^2) (f := fun i => f i * f (k-1-i))
    (by intro i _; unfold f; positivity) pair
  rw [prod_mul_distrib,prod_range_reflect,prod_const,card_range,← pow_two,← pow_mul,
    mul_comm 2, pow_mul] at h
  have e : ∏ i ∈ range k, f i = (k.factorial : ℝ) := by
    rw [Nat.factorial_eq_prod_range_add_one]
    simp only [f,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  rw [e] at h
  exact le_of_sq_le_sq h (by positivity)

theorem big_choose (n k : ℕ) :
    (2 * ((n+1-k:ℕ) : ℝ) / (k+1))^k ≤ (n.choose k : ℝ) := by
  have h := Nat.pow_sub_le_descFactorial n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have h' : (((n+1-k : ℕ):ℝ)^k) ≤ (k.factorial:ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast h
  have est := h'.trans (mul_le_mul_of_nonneg_right (small_factorial k) (by positivity))
  rw [show 2 * ((n+1-k:ℕ) : ℝ) / (k+1) = ((n+1-k:ℕ) : ℝ)/(((k:ℝ)+1)/2) by field_simp,
    div_pow,div_le_iff₀ (by positivity),mul_comm]
  exact est

theorem small_choose (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (3 * n / (k:ℝ))^k := by
  have h := Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k
  have e : Real.exp k ≤ (3 : ℝ)^k := by
    rw [← mul_one (k:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  refine (Nat.choose_le_pow_div k n (α := ℝ)).trans ?_
  rw [div_pow, mul_pow,le_div_iff₀ (by positivity)]
  calc
    _ = ((k:ℝ)^k / (k.factorial:ℝ)) * (n:ℝ)^k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans e) (by positivity)

end TensorFrontier.Cubic.Parity.Amp
