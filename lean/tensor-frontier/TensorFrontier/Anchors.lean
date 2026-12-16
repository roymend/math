import TensorFrontier.RectGates
import TensorFrontier.ProfileInjections
import Mathlib.GroupTheory.Perm.Finite

/-!
# Placing supported indices in a counting-logic environment

A placement is a pair of full permutations. Only the restrictions to
the two indicated sets matter for an anchor. We can drop every variable
except one witness for each of these positions.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open Counting.Play
variable {n m d : ℕ} {X Y : Counting.Table n m} {S : Finset (Fin d)} {e f : Counting.Env d n m}
  {U L : Finset (Fin n)} {V R : Finset (Fin m)} {p r : Moves n m}

def cut {A : Type} (T : Finset A) (p : Equiv.Perm A) : ↥T ↪ A :=
  ⟨fun i => p i.val,p.injective.comp Subtype.val_injective⟩

def Anchored (U : Finset (Fin n)) (V : Finset (Fin m))
    (p r : Moves n m) (S : Finset (Fin d)) (e f : Counting.Env d n m) :=
  Records S e f Sum.inl (cut U p.1) (cut U r.1) ∧
  Records S e f Sum.inr (cut V p.2) (cut V r.2)

def Paired (d : ℕ) (X Y : Counting.Table n m)
    (U : Finset (Fin n)) (V : Finset (Fin m)) (p r : Moves n m) :=
  ∃ S e f, Same (d := d) S X Y e f ∧ Anchored U V p r S e f

theorem Anchored.sub (a : Anchored U V p r S e f) (l : L ⊆ U) (b : R ⊆ V) :
    Anchored L R p r S e f :=
  ⟨fun i => a.1 ⟨i.val,l i.property⟩,fun j => a.2 ⟨j.val,b j.property⟩⟩

theorem Anchored.trim (h : Same S X Y e f) (a : Anchored U V p r S e f) :
    ∃ T, T.card ≤ U.card+V.card ∧ Same T X Y e f ∧ Anchored U V p r T e f := by
  choose u hu x using a.1
  choose v hv y using a.2
  let T := univ.image u ∪ univ.image v
  have sub : T ⊆ S := union_subset (image_subset_iff.mpr fun i _ => hu i)
    (image_subset_iff.mpr fun j _ => hv j)
  refine ⟨T,?_,?_,fun i => ⟨u i,mem_union_left _ (mem_image_of_mem _ (mem_univ i)),x i⟩,
    fun j => ⟨v j,mem_union_right _ (mem_image_of_mem _ (mem_univ j)),y j⟩⟩
  · refine (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans ?_) (card_image_le.trans ?_)) <;> simp
  apply funext
  intro t
  exact propext (h.test _ (t.property.trans sub))

def Agrees (U : Finset (Fin n)) (V : Finset (Fin m)) (p r : Moves n m) :=
  (∀ i ∈ U, p.1 i = r.1 i) ∧ ∀ j ∈ V, p.2 j = r.2 j

theorem same_spots {p' r' : Moves n m} (h : Same S X Y e f)
    (a : Anchored U V p r S e f) (b : Anchored U V p' r' S e f) :
    Agrees U V p p' ↔ Agrees U V r r' := by
  have l (i) (hi : i ∈ U) : p.1 i = p'.1 i ↔ r.1 i = r'.1 i := by
    obtain ⟨j,hj,s,t⟩ := a.1 ⟨i,hi⟩
    obtain ⟨k,hk,u,v⟩ := b.1 ⟨i,hi⟩
    simpa [s,t,u,v,cut] using h.equal hj hk
  have right (i) (hi : i ∈ V) : p.2 i = p'.2 i ↔ r.2 i = r'.2 i := by
    obtain ⟨j,hj,s,t⟩ := a.2 ⟨i,hi⟩
    obtain ⟨k,hk,u,v⟩ := b.2 ⟨i,hi⟩
    simpa [s,t,u,v,cut] using h.equal hj hk
  exact ⟨fun g => ⟨fun i hi => (l i hi).mp (g.1 i hi),
    fun i hi => (right i hi).mp (g.2 i hi)⟩,fun g => ⟨fun i hi => (l i hi).mpr (g.1 i hi),
    fun i hi => (right i hi).mpr (g.2 i hi)⟩⟩

end TensorFrontier.Hom.Rectangular
