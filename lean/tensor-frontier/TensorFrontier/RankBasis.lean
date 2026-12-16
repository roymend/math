import TensorFrontier.Rank
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-!
# Existence of a finite decomposition
-/
noncomputable section
open Finset
namespace TensorFrontier.ArrayTensor
variable {F : Type*} [Field F] {V : Type} [Fintype V] {X : V → Type}

theorem finite_rank [Nonempty V] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (T : ArrayTensor F X) : ∃ r : ℕ, 1 ≤ r ∧ T.RankLE r := by
  classical
  let Y := (i : V) → X i
  let e := (Fintype.equivFin Y).symm
  let a := Classical.ofNonempty (α := V)
  refine ⟨Fintype.card Y,Fintype.card_pos,?_⟩
  refine ⟨fun j i u => (if i = a then T (e j) else 1) * (if e j i = u then 1 else 0),?_⟩
  intro x
  have term (j : Fin (Fintype.card Y)) :
      (∏ i, (if i = a then T (e j) else 1) * (if e j i = x i then 1 else 0)) =
      if j = e.symm x then T x else 0 := by
    rw [prod_mul_distrib, Fintype.prod_boole]
    simp only [prod_ite_eq',mem_univ,↓reduceIte,← funext_iff, e.eq_symm_apply]
    split <;> simp_all
  simp_rw [term]
  simp

theorem exponent_lower [Nonempty V] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (T : ArrayTensor F X) (b : ℕ) (z : ℝ)
    (proof : ∀ s r : ℕ, 1 ≤ s → 1 ≤ r → (T.power s).RankLE r →
      z ≤ Real.logb b r/s) : z ≤ T.exponent b := by
  classical
  obtain ⟨r,hr,h⟩ := finite_rank (T.power 1)
  refine le_csInf ⟨_,1,r,le_rfl,hr,h,rfl⟩ ?_
  rintro _ ⟨s,t,hs,ht,hpow,rfl⟩
  exact proof s t hs ht hpow

end TensorFrontier.ArrayTensor
