import TensorFrontier.RectFrames

/-! # Sharing all equal expressions in a layer -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Tree
variable {A B R : Type} {d s t : ℕ}

theorem relabel_injective {f : A → B} {g : B → A} (e : Function.LeftInverse g f) :
    Function.Injective (relabel f) := by
  apply Function.LeftInverse.injective (g := relabel g)
  rintro ⟨d,x⟩
  exact congrArg (Sigma.mk d) (undo f g e x)

namespace Frame
variable {r : Vertex A} {S : Finset (Vertex A)} (h : Frame r S s)

def includeIn (v : Vertex A) : ↥S := if a : v ∈ S then ⟨v,a⟩ else ⟨r,h.mem⟩

def sub (v : ↥S) : Multiset ↥S := (kids v.val).map h.includeIn

theorem restore (v : ↥S) : (h.sub v).map Subtype.val = kids v.val := by
  rw [sub,Multiset.map_map]
  convert Multiset.map_congr (f := Subtype.val ∘ h.includeIn)
    (g := id) (rfl : kids v.val = kids v.val) (fun w hw => ?_) using 1
  · exact (Multiset.map_id ..).symm
  simp [includeIn,h.closed _ v.property _ hw]

theorem member (v w : ↥S) : w ∈ h.sub v ↔ w.val ∈ kids v.val := by
  rw [← h.restore v]
  constructor
  · exact Multiset.mem_map_of_mem _
  intro a
  obtain ⟨z,hz,hzw⟩ := Multiset.mem_map.mp a
  exact Subtype.ext hzw ▸ hz

include h in
theorem invariant (f : A → A) (e : relabel f r = r) (v : Vertex A)
    (a : v ∈ S) : relabel f v ∈ S := by
  refine h.down (P := fun w => relabel f w ∈ S) (e.symm ▸ h.mem : relabel f r ∈ S)
    (fun u _ t w z => h.closed _ t _ ?_) v a
  rw [kids_relabel]
  exact Multiset.mem_map_of_mem _ z

def perm (f g : A → A) (e : Function.LeftInverse g f) (a : relabel f r = r) :
    Equiv.Perm ↥S :=
  let u : ↥S → ↥S := fun v => ⟨relabel f v.val,h.invariant f a _ v.property⟩
  have i : Function.Injective u :=
    fun _ _ t => Subtype.ext (relabel_injective e (congrArg Subtype.val t))
  Equiv.ofBijective u ⟨i,Finite.surjective_of_injective i⟩

theorem sub_perm (f g : A → A) (e : Function.LeftInverse g f)
    (a : relabel f r = r) (v : ↥S) :
    h.sub (h.perm f g e a v) = (h.sub v).map (h.perm f g e a) := by
  apply Multiset.map_injective (Subtype.val_injective (p := fun x => x ∈ S))
  rw [h.restore,Multiset.map_map]
  change kids (relabel f v.val) = (h.sub v).map (relabel f ∘ Subtype.val)
  rw [kids_relabel,← Multiset.map_map,h.restore]

end Frame

end Tree

end TensorFrontier.Hom.Rectangular
