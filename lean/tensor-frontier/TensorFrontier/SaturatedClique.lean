import TensorFrontier.ContrastProjection
import TensorFrontier.MatchingClique

/-!
# Weighted clique projection with no unused rows or columns

The diagonal block tests equality and upper triangular blocks read
the clique variables. A single nonzero factor, the mixed difference
to the power k², multiplies the integer weights.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial Robust
variable {X Y F : Type} [Fintype X] [Fintype Y] [Field F]
  {M : X → Y → Bool} {k q : ℕ} (A : Side M k q) (B : Side (Function.swap M) k q)

def charges (F : Type) [Field F] (a : Word k q) :=
  (contrast A B : F)^Sq k * (count A B a a : F)

theorem clique :
    output A B (cliqueTable F) = Robust.polynomial 2 (charges A B F) := by
  rw [output,Robust.polynomial,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a,diagonal]
  · rw [charges,map_mul,map_pow,map_intCast,mul_assoc]
  · exact fun b _ e => by rw [disagree (Ne.symm e),mul_zero]
  · simp

theorem clique_projection [CharZero F] (L : Layout M k q)
    (hk : 0 < k) {c : F} (hc : c ≠ 0) :
    ∃ w : Word k q → F, (∀ x, w x ≠ 0) ∧
      Quadratic (cost k (cells X Y)) (C c * polynomial M F) (Robust.polynomial 2 w) := by
  refine ⟨charges L.rows L.cols F,fun x => ?_,?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (contrast_ne L))
      (Nat.cast_ne_zero.mpr (positive L.rows L.cols x x).ne')
  rw [← clique]
  exact (project L.rows L.cols ⟨0,hk⟩ _ clique_degree).scale_source hc

end TensorFrontier.Hom.Inj.Saturated
