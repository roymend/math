import TensorFrontier.RectEncoding
import TensorFrontier.RectTransfer
import TensorFrontier.SymmetricUpper

/-!
# Symmetric circuits over arbitrary rectangles

One circuit realizes three bounds, on the full orbit and on each
side's orbit. The exponent is independent of the pattern sizes,
edge multiplicities and number of summands.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]
open _root_.TensorFrontier.Hom.Rectangular.Tree

variable [CharZero F]

theorem upper (F : Type) [Field F] [CharZero F] (k : ℕ) :
    ∃ b, ∀ n m, ∀ P : Poly F (Fin n) (Fin m), Span .circuit k P →
      ∃ D : Circuit F (Fin n) (Fin m),
        D.val D.root = P ∧ D.Rigid ∧ D.Sides ((n+1)^b) ((m+1)^b) ∧ D.Orbits ((n+m+1)^b) := by
  obtain ⟨t,o⟩ := labeled (F := F) (k+1)
  refine ⟨t+2,fun n m P hp => ?_⟩
  obtain ⟨q,g,c⟩ := expand hp
  obtain ⟨D,_,a,v,_,_,⟨A⟩⟩ := Sym.Provides.addressed (Sym.presentation_upper g) ()
  let d := D.level D.root + 1
  obtain ⟨s,S,h⟩ := fits (roll D d D.root)
  have l := o _ D A a
  have r : h.compile.Rigid := h.rigid fun p => by
    apply congrArg (Sigma.mk d)
    rw [roll_move,D.output]
  refine ⟨h.compile,rational_ext ?_,r,bounds r (everywhere l h)⟩
  intro X
  change read F X (fold leaf (roll D d D.root)) = _
  rw [roll_read D X _ (Nat.lt_succ_self _)]
  change shadow n m F (D.val D.root) X = _
  rw [v]
  exact congrFun c X

end Restriction

end TensorFrontier.Hom.Rectangular
