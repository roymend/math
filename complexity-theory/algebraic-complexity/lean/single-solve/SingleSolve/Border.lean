import OAI.LinearAlgebra.SpectralBooks.BorderComparison
import OAI.LinearAlgebra.SpectralBooks.SquareExponent
import Mathlib.Algebra.Polynomial.Roots

open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Foundation
open Polynomial
noncomputable section
namespace SingleSolve

variable {F X Y Z : Type} [Field F]

def atParam (T : Tensor (Polynomial F) X Y Z) (t : F) : Tensor F X Y Z :=
  fun x y z => (T x y z).eval t

theorem border_of_family [Infinite F] (T : Tensor (Polynomial F) X Y Z)
    {r : ℕ} (hr : ∀ t : F, t ≠ 0 → (atParam T t).RankAtMost r) :
    GeometricBorderRankAtMost (atParam T 0) r := by
  intro p hp
  let ι := algebraMap F (AlgebraicClosure F)
  let q := MvPolynomial.eval₂Hom (Polynomial.C : AlgebraicClosure F →+* _)
    (fun j : X × Y × Z => (T j.1 j.2.1 j.2.2).map ι) p
  have ev (t : F) : q.eval (ι t) = tensorEval (toAlgebraicClosure (atParam T t)) p := by
    change ((Polynomial.evalRingHom (ι t)).comp (MvPolynomial.eval₂Hom
      (Polynomial.C : AlgebraicClosure F →+* Polynomial (AlgebraicClosure F))
      (fun j : X × Y × Z => (T j.1 j.2.1 j.2.2).map ι))) p = _
    refine DFunLike.congr_fun ?_ p
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [tensorEval]
    · intro j
      simp only [RingHom.comp_apply, tensorEval, MvPolynomial.eval_X]
      rw [MvPolynomial.eval₂Hom_X']
      exact Polynomial.eval_map_apply ι t
  have hz : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hi : Set.Infinite {t : F | t ≠ 0} :=
      Set.infinite_univ.sdiff (Set.finite_singleton 0) |>.mono (fun _ h => h.2)
    apply (hi.image (show Function.Injective ι from (algebraMap F _).injective).injOn).mono
    rintro _ ⟨t, ht, rfl⟩
    exact (ev t).trans (hp _ ((hr t ht).map ι))
  rw [← ev, hz, Polynomial.eval_zero]

theorem border_bound (m : ℕ) (hm : 2 ≤ m) (r : ℕ)
    (hω : formalOmega F 1 1 1 = (9 : ℝ) / 4)
    (h : GeometricBorderRankAtMost (matrixTensor F m m m) r) :
    (m : ℝ) ^ ((9 : ℝ) / 4) ≤ (r : ℝ) := by
  have h₁ := asymptoticRank_le_geometricBorderRank (matrixTensor F m m m)
  rw [square_asymptoticRank_eq_rpow_formalOmega F hm, hω] at h₁
  exact h₁.trans (Nat.cast_le.mpr (geometricBorderRank_le_of_atMost h))

end SingleSolve
