import TensorFrontier.PlainCover
import TensorFrontier.ProjectionAccuracy

/-!
# Numerical and additive hardness from one fixed source encoding

All three conclusions use the same ordinary projection game
premise. See docs/PARITY.md for the external theorem, the exact
word format, and the meaning of the seven choices of measure.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness

theorem padding (source : BoundedCover) : LabelCoverInput := by
  obtain ⟨D,k,hard⟩ := source
  refine ⟨D,k,?_⟩
  intro a b c ha hb hc u hu
  have : Finite (LetterOf D k) := Fintype.finite inferInstance
  have : Finite (Data D k a b c) := Fintype.finite inferInstance
  exact precompute (X := Labels k) (Y := Labels k) D hard ha hb hc hu

theorem BoundedCover.numerical (source : BoundedCover) (F : Type*) [Field F] (m : Measure) :
    DisjointAnswers (TriangleProblem F m) ∧ NPHard (TriangleProblem F m) ∧
    ∀ g > 0, DisjointAnswers (GirthProblem F m g) ∧ NPHard (GirthProblem F m g) :=
  Projection.numerical (padding source) F m

theorem BoundedCover.accuracy (source : BoundedCover) (F : Type*) [Field F] (m : Measure)
    (δ : ℕ → ℝ) (budget : Budget δ) :
    DisjointAnswers (triangle F m δ) ∧ NPHard (triangle F m δ) ∧
    ∀ g > 0, DisjointAnswers (atGirth F m δ g) ∧ NPHard (atGirth F m δ g) :=
  Projection.accuracy F m δ (padding source) budget

theorem BoundedCover.additive (source : BoundedCover) (F : Type*) [Field F] (m : Measure)
    (η : ℝ) :
    DisjointAnswers (triangle F m (fun _ => η)) ∧ NPHard (triangle F m (fun _ => η)) ∧
    ∀ g > 0, DisjointAnswers (atGirth F m (fun _ => η) g) ∧
      NPHard (atGirth F m (fun _ => η) g) :=
  Projection.additive F m (padding source) η

end TensorFrontier.Cubic.Parity.Projection
