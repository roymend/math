import TensorFrontier.Tallies
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Bounded integer isolation without randomness

A farthest supported lattice point is the unique maximizer over that
support of the dot product with itself. This works even when the number
of monomials is very large.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
variable {I : Type} [Fintype I]

def score (w x : I → ℕ) := ∑ i, w i * x i

theorem isolate (s : Finset (I → ℕ)) (hs : s.Nonempty) :
    ∃ w ∈ s, ∀ x ∈ s, x ≠ w → score w x < score w w := by
  obtain ⟨w,hw,h⟩ := s.exists_max_image (fun x => score x x) hs
  refine ⟨w,hw,fun x hx ne => ?_⟩
  have e : ∃ i, x i ≠ w i := Function.ne_iff.mp ne
  have lt : 2 * score w x < score w w + score x x := by
    simp only [score,mul_sum,← sum_add_distrib]
    apply sum_lt_sum
    · intro i _
      rcases le_total (w i) (x i) with he | he <;> nlinarith [Nat.mul_le_mul he he]
    · obtain ⟨i,hi⟩ := e
      refine ⟨i,mem_univ _,?_⟩
      rcases lt_or_gt_of_ne hi with h₁|h₁ <;> nlinarith
  have := h x hx
  omega

theorem score_bound {w x : I → ℕ} {d : ℕ} (hw : ∀ i, w i ≤ d) (hx : ∑ i, x i ≤ d) :
    score w x ≤ d*d := by
  calc
    score w x ≤ ∑ i, d*x i := sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hw i)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hx

end TensorFrontier.Hom
