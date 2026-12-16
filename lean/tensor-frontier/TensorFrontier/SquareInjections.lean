import TensorFrontier.BooleanOrbit
import TensorFrontier.CoverSum

/-!
# Orbit sums as injections between equal-size parts

Row and column dimensions can differ. On either side all positions
are used, so an injection onto that side is a permutation.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open Cover
variable {X Y R : Type} [Fintype X] [Fintype Y] [CommSemiring R]
  (M : X → Y → Bool) (Z : X → Y → R)

def filled (x : X ↪ X) (y : Y ↪ Y) :=
  ∏ i, ∏ j, if M i j then Z (x i) (y j) else 1

def backwards (X : Type) [Fintype X] : Equiv.Perm X ≃ (X ↪ X) where
  toFun x := x.symm.toEmbedding
  invFun x := (Equiv.ofBijective x ⟨x.injective,Finite.surjective_of_injective x.injective⟩).symm
  left_inv x := by
    let e := Equiv.ofBijective x.symm.toEmbedding
      ⟨x.symm.injective,Finite.surjective_of_injective x.symm.injective⟩
    apply Equiv.ext
    intro i
    exact x.symm.injective ((e.apply_symm_apply i).trans (x.symm_apply_apply i).symm)
  right_inv _ := Function.Embedding.ext fun _ => rfl

theorem full_injections :
    orbit M (Function.uncurry Z) = ∑ x : X ↪ X, ∑ y : Y ↪ Y, filled M Z x y := by
  unfold orbit
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv (backwards X) _ _ fun x =>
    Fintype.sum_equiv (backwards Y) _ _ fun y => ?_
  unfold term
  rw [Fintype.prod_prod_type]
  refine Fintype.prod_equiv x _ _ fun i => Fintype.prod_equiv y _ _ fun j => ?_
  simp [permuted,backwards]
  exact if_congr Iff.rfl rfl rfl

theorem transpose :
    orbit M (Function.uncurry Z) = orbit (Function.swap M) (Function.uncurry (flip Z)) := by
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p =>
    Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun z => ?_
  rfl

omit [Fintype X] in
theorem free_product (V : Finset Y) (y : Y ↪ Y) (f : Y → R) :
    (∏ b : Y, if b ∈ Set.range (first V y) then 1 else f b) =
      ∏ j : Rest V, f (y j.val) := by
  let e := Equiv.ofBijective y ⟨y.injective,Finite.surjective_of_injective y.injective⟩
  rw [← Equiv.prod_comp e,split_prod V]
  have h (i : ↥V) : e i.val ∈ Set.range (first V y) := ⟨i,rfl⟩
  simp only [ite_eq_left (h _),prod_const_one,one_mul]
  exact prod_congr rfl fun j _ => ite_eq_right (split_apart V y j)

end TensorFrontier.Hom.Inj.Saturated
