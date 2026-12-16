import TensorFrontier.MarkedKind

/-!
# Uniqueness of the extension of every permutation

An extension must send markers to markers by the number of incoming
input wires. The parent of each marker is a sum that receives the
entire address. The address determines its image, and then each
child is determined by its position or by being the unique raw gate.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym


open MvPolynomial
variable {n w : ℕ} {F : Type} [Field F] {m : Model}

namespace DAG
variable (D : DAG F n)

def Extends (π : Γ n) (e : Equiv.Perm D.G) :=
  e D.root = D.root ∧ (∀ g, D.op (e g) = D.op g) ∧
  (∀ g, D.inputs (e g) = (D.inputs g).map (change π)) ∧
  (∀ g, D.children (e g) = (D.children g).map e)

def Rigid := ∀ π e, D.Extends π e → e = D.lift π

theorem unique (h : D.Rigid) (π : Γ n) : ∃! e, D.Extends π e :=
  ⟨D.lift π,⟨D.output π,D.op_eq π,D.inputs_eq π,D.children_eq π⟩,h π⟩

end DAG

namespace Marked
variable (D : DAG F n) (A : Address n D.lift)

theorem same_stamp [CharZero F] (s : D.Sparse) (g : D.G) (i : A.I) {z : Node D.G A.I}
    (h : inputs D A z = inputs D A (mark g i)) :
    ∃ y, z = mark y i ∧ A.color y = A.color g ∧ A.code y i = A.code g i := by
  have big : 2 ≤ (inputs D A z).card := by rw [h]; exact Marker.large ..
  rcases z with t|t|⟨t,j⟩
  · exact (Nat.not_succ_le_self 1 (big.trans (s t))).elim
  · exact (Nat.not_succ_le_zero 1 big).elim
  · obtain ⟨e,rfl,c⟩ := Marker.inject (c := A.color t) (d := A.color g)
      (i := j) (j := i) (x := A.code t j) (y := A.code g i) (F := F) h
    exact ⟨t,rfl,e,c⟩

theorem rigid [CharZero F] (s : D.Sparse) : (gates D A).Rigid := by
  intro π e ext
  let t := D.lift π
  change Equiv.Perm (Node D.G A.I) at e
  have inp (z : Node D.G A.I) : inputs D A (e z) = inputs D A (send t z) :=
    (ext.2.2.1 z).trans ((gates D A).inputs_eq π z).symm
  have child (z u : Node D.G A.I) (h : u ∈ children D z) :
      e u ∈ children D (e z) := by
    have eq : children D (e z) = (children D z).map e := ext.2.2.2 z
    rw [eq]
    exact Multiset.mem_map.mpr ⟨_,h,rfl⟩
  have step (g : D.G) (i : A.I) : ∃ y, e (wrap g) = wrap y ∧ e (mark g i) = mark y i ∧
      A.color y = A.color (t g) ∧ A.code y i = A.code (t g) i := by
    obtain ⟨y,h,c⟩ := same_stamp D A s (t g) i (inp (mark g i))
    have mem := child (wrap g) (mark g i) ((wrap_children D _).mpr (.inr ⟨i,rfl⟩))
    rw [h] at mem
    exact ⟨y,mark_parent D mem,h,c⟩
  have forced (g : D.G) : e (wrap g) = wrap (t g) := by
    obtain ⟨y,h,_,c,_⟩ := step g (Classical.arbitrary _)
    rw [h]
    apply congrArg wrap
    apply A.faithful _ _ c
    intro i
    obtain ⟨z,hz,_,_,d⟩ := step g i
    have eq : y = z := Sum.inl.inj (Sum.inr.inj (h.symm.trans hz))
    exact eq.symm ▸ d
  apply Equiv.ext
  rintro (g|g|⟨g,i⟩)
  · have h := child (wrap g) (raw g) ((wrap_children D _).mpr (.inl rfl))
    rw [forced] at h
    rcases (wrap_children D _).mp h with u|⟨i,u⟩
    · exact u
    have p := inp (raw g)
    rw [u] at p
    have big : 2 ≤ (inputs D A (send t (raw g))).card := by rw [← p];exact Marker.large ..
    exact (Nat.not_succ_le_self 1 (big.trans (s _))).elim
  · exact forced _
  · obtain ⟨y,h,u,_⟩ := step g i
    have eq : y = t g := Sum.inl.inj (Sum.inr.inj (h.symm.trans (forced _)))
    exact u.trans (congrArg (fun z => mark z i) eq)

end Marked

end TensorFrontier.Hom.Sym
