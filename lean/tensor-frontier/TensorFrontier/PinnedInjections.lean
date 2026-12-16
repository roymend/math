import TensorFrontier.TypeInjection

/-!
# Branching over the images of a distinguished subset

If a proposed extension uses an already occupied position, its
contribution must vanish. This lets the two sets of injections be
summed independently with a local zero test at each host position.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover

variable {A X R : Type} (S : Finset A)

abbrev Rest := {a : A // a ∉ S}

def first (x : A ↪ X) : ↥S ↪ X :=
  ⟨fun i => x i.val,fun _ _ e => Subtype.ext (x.injective e)⟩

def rest (x : A ↪ X) : Rest S ↪ X :=
  ⟨fun i => x i.val,fun _ _ e => Subtype.ext (x.injective e)⟩

def apart (x : ↥S ↪ X) (z : Rest S ↪ X) : Prop := ∀ i, z i ∉ Set.range x

theorem split_apart (x : A ↪ X) : apart S (first S x) (rest S x) := by
  rintro i ⟨j,h⟩
  have u : j.val = i.val := x.injective h
  exact i.property (u ▸ j.property)

theorem split_injective :
    Function.Injective (fun x : A ↪ X => (first S x,rest S x)) := by
  intro x y h
  apply Function.Embedding.ext
  intro i
  by_cases e : i ∈ S
  · exact DFunLike.congr_fun (congrArg Prod.fst h) ⟨i,e⟩
  · exact DFunLike.congr_fun (congrArg Prod.snd h) ⟨i,e⟩

theorem merge (x : ↥S ↪ X) (z : Rest S ↪ X) (h : apart S x z) :
    ∃ f : A ↪ X, first S f = x ∧ rest S f = z := by
  let v (i : A) := if p : i ∈ S then x ⟨i,p⟩ else z ⟨i,p⟩
  have inj : Function.Injective v := by
    intro i j e
    unfold v at e
    split_ifs at e with a b c
    · exact congrArg Subtype.val (x.injective e)
    · exact (h _ ⟨_,e⟩).elim
    · exact (h _ ⟨_,e.symm⟩).elim
    · exact congrArg Subtype.val (z.injective e)
  refine ⟨⟨v,inj⟩,Function.Embedding.ext fun i => ?_,Function.Embedding.ext fun j => ?_⟩
  · exact dite_eq_left i.property
  · exact dite_eq_right j.property

variable [Fintype A] [Fintype X]

theorem split_sum [AddCommMonoid R] (w : (↥S ↪ X) → (Rest S ↪ X) → R)
    (h : ∀ x z, ¬ apart S x z → w x z = 0) :
    (∑ f : A ↪ X, w (first S f) (rest S f)) = ∑ x, ∑ z, w x z := by
  let B := fun f : A ↪ X => (first S f,rest S f)
  rw [← Fintype.sum_prod_type' (f := w)]
  change (∑ f, Function.uncurry w (B f)) = ∑ p, Function.uncurry w p
  rw [← sum_image (f := Function.uncurry w)
    (g := B) (split_injective S).injOn]
  apply sum_subset (subset_univ _)
  rintro ⟨x,z⟩ _ out
  apply h
  intro p
  obtain ⟨f,a,b⟩ := merge S x z p
  exact out (mem_image.mpr ⟨f,mem_univ _,Prod.ext a b⟩)

theorem split_prod [CommMonoid R] (f : A → R) :
    (∏ i, f i) = (∏ i : ↥S, f i.val) * (∏ i : Rest S, f i.val) := by
  let e := Equiv.sumCompl (fun i => i ∈ S)
  rw [← Equiv.prod_comp e f,Fintype.prod_sum_type]
  rfl

end TensorFrontier.Hom.Inj.Cover
