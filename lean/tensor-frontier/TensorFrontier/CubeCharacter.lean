import TensorFrontier.AverageCube

/-!
# Orthogonality of signs on the Boolean cube
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

abbrev Cube (X : Type) := X → Bool

def spin (x : Bool) : ℝ := if x then -1 else 1

def factor (s x : Bool) : ℝ := if s then spin x else 1

theorem spin_sq (x : Bool) : spin x ^ 2 = 1 := by cases x <;> norm_num [spin]

theorem factor_xor (s x y : Bool) : factor s (xor x y) = factor s x * factor s y := by
  cases s <;> cases x <;> cases y <;> norm_num [factor, spin]

private theorem orth_bit (x y : Bool) :
    (𝔼 s : Bool, factor s x * factor s y) = if x = y then (1:ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  cases x <;> cases y <;> norm_num [factor, spin]

variable {X : Type} [Fintype X]

def walsh (s x : Cube X) : ℝ := ∏ i, factor (s i) (x i)

theorem orthogonal (x y : Cube X) :
    (𝔼 s, walsh s x * walsh s y) = if x = y then (1:ℝ) else 0 := by
  simp only [walsh, ← prod_mul_distrib]
  rw [average_pi (fun i s => factor s (x i) * factor s (y i))]
  simp only [orth_bit, prod_boole, mem_univ, forall_true_left]
  simp only [funext_iff]

theorem kernel_sum (x y : Cube X) :
    (∑ s, walsh s x * walsh s y) = if x = y then (Fintype.card (Cube X) : ℝ) else 0 := by
  have h := orthogonal x y
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity)] at h
  rw [h]
  split <;> simp

end TensorFrontier.Cubic.Parity.Projection
