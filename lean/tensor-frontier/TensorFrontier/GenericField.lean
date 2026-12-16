import TensorFrontier.ZeroSet
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-! # A common field for polynomial identity tests -/
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators
namespace TensorFrontier.Moments

abbrev Generic (F : Type) [Field F] := AlgebraicClosure (FractionRing (MvPolynomial ℕ F))

theorem generic_rich (F : Type) [Field F] : Rich F (Generic F) := by
  intro I _
  let A := MvPolynomial ℕ F
  let E := FractionRing A
  let L := AlgebraicClosure E
  let f := IsScalarTower.toAlgHom F A E
  let g := IsScalarTower.toAlgHom F E L
  have h := (algebraicIndependent_X ℕ F).map' (f := f) (IsFractionRing.injective A E)
  have hh := h.map' (f := g) g.injective
  let i : I → ℕ := fun j => (Fintype.equivFin I j).val
  exact ⟨_,hh.comp i (Fin.val_injective.comp (Fintype.equivFin I).injective)⟩

end TensorFrontier.Moments
