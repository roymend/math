import TensorFrontier.PairedTarget

/-!
# Deterministic transfer from the published subcubic cut gap

The single external premise is Chuzhoy and Khanna, "Polynomial Flow-Cut
Gaps and Hardness of Directed Cut Problems", Theorem 5.1, in the explicit
port encoding and machine model. The proof supplies the completion to a
regular cubic graph, rational thresholds and the full promise reduction.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Paired

open Girth Words

theorem rational_test (u v : ℚ) (c n d : ℕ) (a : ℚ) :
    threshold u v c n d a ↔ (u+v)*d < 2 * (a - (2*c+3)*n + d) := by
  unfold threshold
  exact_mod_cast Iff.rfl

theorem rational_error (u v : ℚ) (c : ℕ) :
    error u v c = (( (v-u) / (4 * (2*(c:ℚ)+3)) : ℚ) : ℝ) := by
  simp [error]

theorem integral_overhead (X : Type) [Fintype X] :
    overhead X = ((30 * (3 * Fintype.card X + 1) : ℕ) : ℝ) := by
  simp [overhead,Plug.capacity]

/-- The same two rational parameters work for all fields, objectives
and girth requirements. The tolerated relative error depends on the
overhead of the selected construction. -/
theorem deterministic
    (published : ∃ ε γ : ℝ, 0 < ε ∧ ε < 1/2 ∧ 1/2 < γ ∧
       NPHard (Input ((1-ε)*γ) γ)) :
    ∃ u v : ℚ, u < v ∧ 0 < error u v 30 ∧
    ∀ (F : Type*) [Field F] (m : Measure),
      DisjointAnswers (triangle F m u v) ∧ NPHard (triangle F m u v) ∧
      ∀ g > 0, 0 < error u v (overhead (State g)) ∧
        DisjointAnswers (girth F m u v g) ∧ NPHard (girth F m u v g) := by
  obtain ⟨ε,γ,he,_,hg,hard⟩ := published
  have split : (1-ε)*γ < γ := by nlinarith only [he,hg]
  obtain ⟨u,su,ut⟩ := exists_rat_btwn split
  obtain ⟨v,uv,vt⟩ := exists_rat_btwn ut
  have lt : u < v := by exact_mod_cast uv
  refine ⟨u,v,lt,error_pos lt (by norm_num),?_⟩
  intro F field m
  refine ⟨unique F m _ lt (by norm_num),triangle_hardness F m su lt vt hard,?_⟩
  intro g h
  exact ⟨error_pos lt (overhead_ge _),unique F m _ lt (overhead_ge _),
    girth_hardness F m su lt vt hard h⟩

end TensorFrontier.Cubic.Hardness.Paired
