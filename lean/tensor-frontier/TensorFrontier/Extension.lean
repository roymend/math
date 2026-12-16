import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Matching two independent lists of values -/
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {K L I : Type} [Field K] [Field L] [Algebra K L]

theorem negate {x : I → L} (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent K (fun i => -x i) := by
  let neg : MvPolynomial I K →ₐ[K] MvPolynomial I K := aeval (fun i => -X i)
  have inv : neg.comp neg = AlgHom.id K (MvPolynomial I K) := by
    ext i
    simp [neg]
  have eq : (aeval x).comp neg = aeval (fun i => -x i) := by
    ext i
    simp [neg]
  rw [algebraicIndependent_iff_injective_aeval,← eq]
  apply Function.Injective.comp (algebraicIndependent_iff_injective_aeval.mp hx)
  exact Function.LeftInverse.injective (g := neg) fun a =>
    DFunLike.congr_fun inv a

/-- A choice of independent target values extends to a specialization of
the original polynomial ring into an algebraically closed field. -/
theorem extend [Fintype I] [IsAlgClosed L] {x : I → MvPolynomial I K}
    {y : I → L} (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) :
    ∃ g : MvPolynomial I K →ₐ[K] L, ∀ i, g (x i) = y i := by
  let A := Algebra.adjoin K (Set.range x)
  let f : A →ₐ[K] L := (aeval y).comp hx.aevalEquiv.symm.toAlgHom
  have hf : Function.Injective f :=
    (algebraicIndependent_iff_injective_aeval.mp hy).comp hx.aevalEquiv.symm.injective
  let : Algebra A L := f.toRingHom.toAlgebra
  let : IsScalarTower K A L := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : Module.IsTorsionFree A L := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let : Module.IsTorsionFree A (MvPolynomial I K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (fun _ _ h => Subtype.ext h)
  have basis := hx.isTranscendenceBasis_of_trdeg_le_of_finite (by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id])
  let : Algebra.IsAlgebraic A (MvPolynomial I K) := basis.isAlgebraic
  let g : MvPolynomial I K →ₐ[A] L := IsAlgClosed.lift
  refine ⟨g.restrictScalars K,fun i => ?_⟩
  have h := g.commutes (hx.aevalEquiv (X i))
  change g (algebraMap _ _ (hx.aevalEquiv (X i))) = f (hx.aevalEquiv (X i)) at h
  rw [hx.algebraMap_aevalEquiv,aeval_X] at h
  change g (x i) = y i
  rw [h]
  simp only [f, AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply, aeval_X]

/-- An extra independent value cannot be recovered from this many variables. -/
theorem overcrowded [Fintype I] {z : Option I → L} (hz : AlgebraicIndependent K z)
    (g : MvPolynomial I K →ₐ[K] L) (u : Option I → MvPolynomial I K)
    (h : ∀ i, g (u i) = z i) : False := by
  have ha : AlgebraicIndependent K (g ∘ u) := (show g ∘ u = z from funext h).symm ▸ hz
  have hb := (AlgebraicIndependent.of_comp g ha).cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fintype,Cardinal.mk_fintype,
    Fintype.card_option] at hb
  exact Nat.not_succ_le_self _ (by exact_mod_cast hb)

end TensorFrontier.Moments
