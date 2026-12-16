import TensorFrontier.ParityTable
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniform averaging of products on finite cubes
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem average_pi (f : X → Y → ℝ) :
    (𝔼 z : X → Y, ∏ i, f i (z i)) = ∏ i, 𝔼 j, f i j := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib, Fintype.prod_sum]
  simp

theorem average_pair (f : X × Y → ℝ) :
    (𝔼 z : X × Y, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← expect_product]
  simp

theorem average_both (f : X → ℝ) (g : Y → ℝ) :
    (𝔼 z : X × Y, f z.1 * g z.2) = (𝔼 x, f x) * (𝔼 y, g y) := by
  rw [average_pair]
  simp_rw [← mul_expect, ← expect_mul]

end TensorFrontier.Cubic.Parity.Projection
