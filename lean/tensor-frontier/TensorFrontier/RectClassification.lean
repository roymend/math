import TensorFrontier.RectFeasible
import Mathlib.Algebra.CharZero.Infinite

/-!
# A four-way classification for rectangular orbit sums

We allow nonzero scalings in the coefficient field, independently
for every instance. The bound on row types is needed only to infer
bounded deletion from bounded counting width. Comparability is used
only when passing from small orbits to bounded counting width.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open Inj.Saturated MvPolynomial
variable {I F : Type} [Field F] [CharZero F] {P : Series I} {c : I → F}

theorem eval_series (i : I) (X : Counting.Table (P.n i) (P.m i)) :
    read F X (P.poly c i) = c i * (calculate (P.matrix i) X : F) := by
  rw [Series.poly,map_mul,read,eval_C]
  apply congrArg (c i * ·)
  simp only [polynomial,calculate,orbit,term,map_sum,map_prod,Rat.cast_sum,Rat.cast_prod]
  refine sum_congr rfl fun p _ => prod_congr rfl fun z _ => ?_
  split <;> simp [Function.uncurry]

theorem width_iff (hc : ∀ i, c i ≠ 0) (few : P.FewTypes) :
    Bounded (P.poly c) ↔ P.Deletions := by
  constructor
  · rintro ⟨d,w⟩
    apply (Series.logic (a := fun _ => 1) few (fun _ => one_ne_zero)).mp
    refine ⟨d,fun i X Y t => ?_⟩
    have e := w i X Y t
    rw [eval_series,eval_series] at e
    exact congrArg (fun x : ℚ => 1*x)
      (Rat.cast_injective (α := F) (mul_left_cancel₀ (hc i) e))
  intro h
  obtain ⟨d,t⟩ := h.logical (fun _ => 1)
  refine ⟨d,fun i X Y w => ?_⟩
  have e := t i X Y w
  simp only [one_mul] at e
  rw [eval_series,eval_series,e]

theorem classification (hc : ∀ i, c i ≠ 0) (few : P.FewTypes)
    (comp : Comparable P.n P.m) :
    (Bounded (P.poly c) ↔ P.Deletions) ∧
    (SmallOrbits (P.poly c) ↔ P.Deletions) ∧
    (SmallRigid (P.poly c) ↔ P.Deletions) := by
  have w := width_iff hc few
  have o : SmallOrbits (P.poly c) → P.Deletions := fun h => w.mp (h.width comp)
  exact ⟨w,⟨o,fun h => (thin_symmetric h c).orbits⟩,
    fun h => o h.orbits,fun h => thin_symmetric h c⟩

end TensorFrontier.Hom.Rectangular
