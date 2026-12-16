import TensorFrontier.CloneHost
import Mathlib.GroupTheory.Perm.Finite

/-!
# Injections of typed vertices

Label each host position by the type it receives, using none for an
unused position. The resulting functions form one orbit under the
symmetric group. All fibers of the labeling map have the same size.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover

variable {A X T : Type} (t : A → T)

def tag (z : A ↪ X) (i : X) : Option T :=
  if h : i ∈ Set.range z then some (t h.choose) else none

theorem tag_at (z : A ↪ X) (a : A) : tag t z (z a) = some (t a) := by
  have h : z a ∈ Set.range z := ⟨a,rfl⟩
  simp only [tag,dite_eq_left h,z.injective h.choose_spec]

def shift (u : Equiv.Perm X) (z : A ↪ X) := z.trans u.toEmbedding

theorem tag_shift (u : Equiv.Perm X) (z : A ↪ X) (i : X) :
    tag t (shift u z) (u i) = tag t z i := by
  by_cases h : i ∈ Set.range z
  · obtain ⟨a,rfl⟩ := h
    exact (tag_at t (shift u z) a).trans (tag_at t z a).symm
  · have e : u i ∉ Set.range (shift u z) := by
      rintro ⟨a,ha⟩
      exact h ⟨a,u.injective ha⟩
    simp [tag,h,e]

theorem shift_cancel (u : Equiv.Perm X) (z : A ↪ X) : shift u.symm (shift u z) = z := by
  exact Function.Embedding.ext fun i => u.symm_apply_apply _

abbrev fiber (x : X → Option T) := {z : A ↪ X // tag t z = x}

variable [Fintype X]

theorem tag_tally (z w : A ↪ X) : tally (tag t z) = tally (tag t w) := by
  have : Finite A := Finite.of_injective _ z.injective
  obtain ⟨u,hu⟩ := Equiv.Perm.exists_extending_pair z w z.injective w.injective
  have e : shift u z = w := Function.Embedding.ext hu
  exact tally_equiv u fun i => by rw [← e,tag_shift]

def reindex {x y : X → Option T} (u : Equiv.Perm X) (h : ∀ i, x i = y (u i)) :
    fiber t x ≃ fiber t y where
  toFun z := ⟨shift u z.val, by
    funext j
    obtain ⟨i,rfl⟩ := u.surjective j
    rw [tag_shift,z.property,h]⟩
  invFun w := ⟨shift u.symm w.val,by
    funext i
    have e := tag_shift t u.symm w.val (u i)
    rw [u.symm_apply_apply,w.property,← h] at e
    exact e⟩
  left_inv z := Subtype.ext (shift_cancel u z.val)
  right_inv w := Subtype.ext (shift_cancel u.symm w.val)

variable [Fintype A] [Fintype T]

theorem fiber_card (z : A ↪ X) (x : X → Option T) :
    Fintype.card (fiber t x) =
      if tally x = tally (tag t z) then Fintype.card (fiber t (tag t z)) else 0 := by
  split
  next h =>
    obtain ⟨u,r⟩ := match_tally h
    exact Fintype.card_congr (reindex t u r)
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun w => h (w.property ▸ tag_tally t w.val z)⟩

end TensorFrontier.Hom.Inj.Cover
