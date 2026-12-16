import TensorFrontier.EdgeBridge
import TensorFrontier.CoverAccuracy

/-!
# Hardness from ordinary projection games given as edge lists

The starting incidence table is now computed from projections and
binary endpoint identifiers. The remaining input is Theorem A.5 of
Cohen-Addad, Karthik and Lee in the word model in EdgeSource.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Hardness

theorem Source.numerical (source : Source) (F : Type*) [Field F] (m : Measure) :
    DisjointAnswers (TriangleProblem F m) ∧ NPHard (TriangleProblem F m) ∧
    ∀ g > 0, DisjointAnswers (GirthProblem F m g) ∧ NPHard (GirthProblem F m g) :=
  source.bounded.numerical F m

theorem Source.accuracy (source : Source) (F : Type*) [Field F] (m : Measure)
    (δ : ℕ → ℝ) (budget : Budget δ) :
    DisjointAnswers (triangle F m δ) ∧ NPHard (triangle F m δ) ∧
    ∀ g > 0, DisjointAnswers (atGirth F m δ g) ∧ NPHard (atGirth F m δ g) :=
  source.bounded.accuracy F m δ budget

theorem Source.additive (source : Source) (F : Type*) [Field F] (m : Measure)
    (η : ℝ) :
    DisjointAnswers (triangle F m (fun _ => η)) ∧ NPHard (triangle F m (fun _ => η)) ∧
    ∀ g > 0, DisjointAnswers (atGirth F m (fun _ => η) g) ∧
      NPHard (atGirth F m (fun _ => η) g) :=
  source.bounded.additive F m η

end TensorFrontier.Cubic.Parity.Projection.EdgeList
