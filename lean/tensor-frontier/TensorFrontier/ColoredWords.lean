import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The weighted transversal polynomial, with one table per set of colors -/
noncomputable section
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Robust
variable {k q r : ℕ} {K : Type} [Field K]

abbrev Word (k q : ℕ) := Fin k → Fin q
abbrev Slot (k r : ℕ) := {S : Finset (Fin k) // S.card = r}
abbrev Entry (h : Slot k r) (q : ℕ) := ↥h.val → Fin q
abbrev Variable (k r q : ℕ) := Σ h : Slot k r, Entry h q

def restrictTo (x : Word k q) (h : Slot k r) : Entry h q := fun i => x i.val

def polynomial (r : ℕ) (w : Word k q → K) : MvPolynomial (Variable k r q) K :=
  ∑ x, C (w x) * ∏ h : Slot k r, X ⟨h,restrictTo x h⟩

end TensorFrontier.Robust
