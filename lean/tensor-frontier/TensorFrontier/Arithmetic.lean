import OAI.Hierarchy.DegreeBorder
import OAI.Hierarchy.Models
import OAI.Hierarchy.GraphContractions

/-! # The three nonuniform arithmetic models -/

noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical
namespace TensorFrontier

inductive Model
  | formula
  | abp
  | circuit
  deriving DecidableEq

namespace Model

def computes (m : Model) {F σ : Type} [Field F] [Fintype σ]
    (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  match m with
  | .formula => HasFormula s p
  | .abp => HasABP s p
  | .circuit => circuitSize p ≤ s

def border (m : Model) {F σ : Type} [Field F] [Fintype σ]
    (d s : ℕ) (p : MvPolynomial σ F) : Prop :=
  DegreeBorderAtMost m.computes d s p

end Model
end TensorFrontier
