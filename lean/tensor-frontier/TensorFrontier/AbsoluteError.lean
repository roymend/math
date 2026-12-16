import TensorFrontier.AdditiveGap

/-!
# Additive approximation on succinct descriptions of growing order

Zhou, Problem 8.6, asks about additive error. The source hypothesis
below is the same as in Paired.deterministic, from Chuzhoy and Khanna,
Theorem 5.1. No numerical cubic approximation threshold is needed.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Additive

open Paired

theorem rational_comparison (u v : ℚ) (c r n d : ℕ) (a : ℚ) :
    threshold u v c n d ((a:ℝ)/r) ↔ (u+v)*d < 2 * (a/r - (2*c+3)*n + d) := by
  simpa using rational_test u v c n d (a/r)

/-- For every fixed nonnegative additive error, even at any fixed
positive girth bound. The number of copies depends only on the error
and the two rational separators, never on the size of the instance. -/
theorem any_additive_error
    (published : ∃ ε γ : ℝ, 0 < ε ∧ ε < 1/2 ∧ 1/2 < γ ∧
       NPHard (Input ((1-ε)*γ) γ)) :
    ∃ u v : ℚ, u < v ∧ ∀ η : ℝ, 0 ≤ η → ∃ r : ℕ, 0 < r ∧
      ∀ (F : Type*) [Field F] (m : Measure),
        DisjointAnswers (tri F m r u v η) ∧ NPHard (tri F m r u v η) ∧
        ∀ g > 0, DisjointAnswers (sparseGraph F m r u v η g) ∧
          NPHard (sparseGraph F m r u v η g) := by
  obtain ⟨ε,γ,he,_,hg,hard⟩ := published
  have split : (1-ε)*γ < γ := by nlinarith only [he,hg]
  obtain ⟨u,su,ut⟩ := exists_rat_btwn split
  obtain ⟨v,uv,vt⟩ := exists_rat_btwn ut
  have lt : u < v := by exact_mod_cast uv
  refine ⟨u,v,lt,?_⟩
  intro η hη
  obtain ⟨r,hr,scale⟩ := scale_exists η lt
  refine ⟨r,hr,?_⟩
  intro F field m
  refine ⟨unique_answer F m _ hη,triangle_reduction F m hr hη scale su lt vt hard,?_⟩
  intro g h
  exact ⟨unique_answer F m _ hη,girth_reduction F m hr hη scale su lt vt hard h⟩

end TensorFrontier.Cubic.Hardness.Additive
