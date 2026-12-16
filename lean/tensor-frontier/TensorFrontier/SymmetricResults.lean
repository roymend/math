import TensorFrontier.SymmetricUpper

/-!
# Symmetric lower bounds for signed sums

The symmetric characterizations require no assumption on spectral
geometry. Only the last comparisons with general computational models
take the geometric input.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom


open OAI.Computability.VPVNP
variable {F : Type} [Field F] [CharZero F] {P : Signed F}

namespace Signed

theorem symmetric (m : Model) (v : P.Total) (hh : P.WideLists) :
    Sym.Symmetric m P.poly ↔ P.Bounded m :=
  (Sym.characterization m _).trans (representation m v hh)

theorem symmetric_slack (m : Model) {a : ℕ} (ha : 0 < a) (v : P.Margin a) :
    Sym.Symmetric m P.poly ↔ P.Bounded m :=
  (Sym.characterization m _).trans (representation_slack m ha v)

theorem symmetric_positive (m : Model) (nc : ∀ n, NoCancellation (P.c n)) :
    Sym.Symmetric m P.poly ↔ P.Bounded m :=
  (Sym.characterization m _).trans (representation_positive m nc)

end Signed

theorem Single.symmetric (F : Type) [Field F] [CharZero F] (P : ℕ → Pattern) (m : Model) :
    Sym.Symmetric m (fun n => (P n).polynomial F n) ↔ Single.Bounded P m :=
  (Sym.characterization m _).trans (Single.representation F P m)

theorem Signed.symmetric_ordinary (flats : Flats F) (m : Model) (v : P.Total)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    (Sym.Symmetric m P.poly ↔ P.Easy m) ∧ (Sym.Symmetric m P.poly ↔ P.BorderEasy m) := by
  have s := Signed.symmetric m v (Signed.wide_of_poly hp)
  have a := Signed.classification_of_flats flats m v dp hp
  exact ⟨s.trans a.1.symm,s.trans a.2.symm⟩

end TensorFrontier.Hom
