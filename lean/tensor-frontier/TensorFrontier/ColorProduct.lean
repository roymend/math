import TensorFrontier.ColorFilter
import Mathlib.Data.Fintype.Pi

/-! # Choosing one cell independently from each block -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

variable {E J R : Type} [Fintype E] [Fintype J] [DecidableEq J] [CommSemiring R]

theorem expand_colors (tag : E → J) (w : E → R) :
    (∏ j, ∑ e, if tag e = j then w e else 0) =
      ∑ S : Finset E, if colorful (fun e => some (tag e)) S then ∏ e ∈ S, w e else 0 := by
  let ok (f : J → E) := ∀ j, tag (f j) = j
  have inject (f : J → E) (h : ok f) : Function.Injective f :=
    Function.LeftInverse.injective (g := tag) h
  have expand (f : J → E) :
      (∏ j, if tag (f j) = j then w (f j) else 0) =
        if ok f then ∏ j, w (f j) else 0 := by
    by_cases h : ok f
    · rw [ite_eq_left h]
      exact prod_congr rfl fun j _ => ite_eq_left (h j)
    rw [ite_eq_right h]
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
  rw [Fintype.prod_sum]
  simp only [expand]
  rw [← sum_filter,← sum_filter]
  apply sum_bij (fun f _ => univ.image f)
  · intro f hf
    have h := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,?_,fun j => ⟨f j,mem_image_of_mem _ (mem_univ j),?_⟩⟩
    · rw [card_image_of_injective _ (inject _ h),card_univ]
    exact congrArg some (h j)
  · intro f hf g hg e
    funext j
    have a := (mem_filter.mp hf).2
    have b := (mem_filter.mp hg).2
    have m : f j ∈ univ.image g := e ▸ mem_image_of_mem f (mem_univ j)
    obtain ⟨i,_,t⟩ := mem_image.mp m
    have ij : i = j := (b i).symm.trans ((congrArg tag t).trans (a j))
    exact t.symm.trans (congrArg g ij)
  · intro S hs
    obtain ⟨c,h⟩ := (mem_filter.mp hs).2
    choose f hf e using h
    have a : ok f := fun j => Option.some.inj (e j)
    refine ⟨f,mem_filter.mpr ⟨mem_univ _,a⟩,eq_of_subset_of_card_le
      (image_subset_iff.mpr (fun j _ => hf j)) ?_⟩
    rw [c,card_image_of_injective _ (inject _ a),card_univ]
  intro f hf
  exact (prod_image (f := w) (inject _ (mem_filter.mp hf).2).injOn).symm

end TensorFrontier.Hom.Inj.Saturated
