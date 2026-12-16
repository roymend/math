import TensorFrontier.CubeCharacter

/-!
# Inversion and squared coefficients of a Boolean table
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

abbrev Table (X : Type) := Cube X → Bool

variable {X : Type} [Fintype X]

def coeff (a : Table X) (s : Cube X) := 𝔼 x, spin (a x) * walsh s x

theorem inversion (a : Table X) (x : Cube X) :
    (∑ s, coeff a s * walsh s x) = spin (a x) := by
  unfold coeff
  simp_rw [expect_mul, mul_assoc]
  rw [← expect_sum_comm]
  simp_rw [← mul_sum, kernel_sum]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq']
  exact mul_div_cancel_right₀ _ (by positivity)

theorem parseval (a : Table X) :
    ∑ s, coeff a s ^ 2 = 1 := by
  calc
    _ = ∑ s, 𝔼 x, spin (a x) * (coeff a s * walsh s x) := by
      refine sum_congr rfl fun s _ => ?_
      rw [pow_two, coeff, mul_expect]
      exact expect_congr rfl fun x _ => by ring
    _ = 𝔼 x, spin (a x) * spin (a x) := by
      rw [← expect_sum_comm]
      simp_rw [← mul_sum,inversion]
    _ = 1 := by simp_rw [← pow_two,spin_sq,Fintype.expect_const]

end TensorFrontier.Cubic.Parity.Projection
