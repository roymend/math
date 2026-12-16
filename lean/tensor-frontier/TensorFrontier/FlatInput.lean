import TensorFrontier.CopyProof
import TensorFrontier.ExcludedGrid
import TensorFrontier.Classification
import OAI.Hierarchy.Homogenization

/-!
# What remains if one imports just the Euclidean flat theorem

This short build takes as input only the existence of Euclidean
spectral placements on the algebraic closure in arbitrary positive
dimension. Homogenization and the copying theorem are derived.
The full build supplies the existence theorem as well.
-/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
namespace TensorFrontier

def Flats (F : Type) [Field F] :=
  ∀ d : ℕ, 0 < d → HasSpectralFlat (AlgebraicClosure F) d

theorem Flats.input {F : Type} [Field F] (h : Flats F) : State.EuclideanInput F :=
  State.euclidean_of_flats (allHomogeneousFlats_of_flats h)

namespace Hom.Signed
variable {F : Type} [Field F] [CharZero F] {P : Signed F}

theorem classification_of_flats (flats : Flats F) (m : Model)
    (v : P.Total) (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.Classification m :=
  classification flats.input (exclusion m) v dp hp

theorem unbounded_treewidth (flats : Flats F)
    (v : P.Total) (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count)
    (wide : ¬P.Bounded .circuit) : ¬P.Easy .circuit ∧ ¬P.BorderEasy .circuit :=
  no_VP flats.input grid_theorem v dp hp wide

theorem treewidth (flats : Flats F)
    (v : P.Total) (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.Classification .circuit :=
  classification flats.input grid_theorem v dp hp

theorem pathwidth (flats : Flats F)
    (v : P.Total) (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.Classification .abp :=
  classification flats.input forest_theorem v dp hp

theorem treedepth (flats : Flats F)
    (v : P.Total) (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.Classification .formula :=
  classification flats.input trivial v dp hp

end Hom.Signed
end TensorFrontier
