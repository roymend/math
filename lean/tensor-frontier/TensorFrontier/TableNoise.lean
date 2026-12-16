import TensorFrontier.FiberSign

/-!
# Independent error in one thousandth of the trials
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

abbrev Trial := Fin 1000

def errorBit (u : Trial) := decide (u = 0)

def damp : ℝ := 499/500

theorem trial (b : Bool) :
    (𝔼 u : Trial, factor b (errorBit u)) = if b then damp else 1 := by
  cases b
  · simp [factor]
  · have eq (u : Trial) : factor true (errorBit u) = 1 - (if u = 0 then 2 else 0) := by
      by_cases e : u = 0 <;> norm_num [e,factor,spin,errorBit]
    rw [Fintype.expect_eq_sum_div_card]
    simp_rw [eq]
    rw [sum_sub_distrib,Fintype.sum_ite_eq' 0 (fun _ => (2:ℝ))]
    norm_num [damp, Trial]

variable {X : Type} [Fintype X]

def active (s : Cube X) := univ.filter fun i => s i = true

def errors (w : X → Trial) : Cube X := errorBit ∘ w

theorem average_noise (s : Cube X) :
    (𝔼 w, walsh s (errors w)) = damp ^ (active s).card := by
  simp only [walsh,errors,Function.comp_apply]
  rw [average_pi (fun i u => factor (s i) (errorBit u))]
  simp_rw [trial]
  rw [prod_ite]
  simp [active]

theorem damp_bound (n : ℕ) : (n:ℝ) * damp ^ n ≤ 500 := by
  have h : (n:ℝ) * damp ^ n + 500 * damp ^ n ≤ 500 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      unfold damp at *
      nlinarith only [ih,mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (pow_nonneg (show (0:ℝ) ≤ 499/500 by norm_num) n),
        pow_nonneg (show (0:ℝ) ≤ 499/500 by norm_num) n]
  exact le_trans (le_add_of_nonneg_right (by unfold damp; positivity)) h

end TensorFrontier.Cubic.Parity.Projection
