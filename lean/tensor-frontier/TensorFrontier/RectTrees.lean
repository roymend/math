import TensorFrontier.RectGates
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Finset.Union

/-!
# Syntax for symmetric circuit constructions

A layer-d expression has children in layer d-1. Siblings form
an unordered multiset. Sharing all equal expressions in a layer
will give a rigid circuit, including when a layer has empty gates.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Tree
variable {A B R : Type} {d s t : ℕ}

def Layer (A : Type) : ℕ → Type
  | 0 => A
  | d+1 => Bool × Multiset (Layer A d)

def tip (a : A) : Layer A 0 := a

def fork (op : Bool) (l : Multiset (Layer A d)) : Layer A (d+1) := (op,l)

def subst (f : A → B) : ∀ {d : ℕ}, Layer A d → Layer B d
  | 0, a => f a
  | d+1, u => fork u.1 (u.2.map (subst (d := d) f))

theorem subst_tip (f : A → B) (a : A) : subst f (tip a) = tip (f a) := rfl

theorem subst_fork (f : A → B) (op : Bool) (l : Multiset (Layer A d)) :
    subst f (fork op l) = fork op (l.map (subst f)) := rfl

theorem undo (f : A → B) (g : B → A) (e : Function.LeftInverse g f)
    (x : Layer A d) : subst g (subst f x) = x := by
  induction d with
  | zero => exact e x
  | succ d ih =>
    obtain ⟨o,l⟩ := x
    change subst g (subst f (fork o l)) = fork o l
    rw [subst_fork,subst_fork,Multiset.map_map,
      show subst g ∘ subst (d := d) f = id from funext ih,Multiset.map_id]

def fold [CommSemiring R] (f : A → R) : ∀ {d : ℕ}, Layer A d → R
  | 0, a => f a
  | d+1, t => join t.1 (t.2.map (fold (d := d) f))

theorem fold_fork [CommSemiring R] (f : A → R) (op : Bool) (l : Multiset (Layer A d)) :
    fold f (fork op l) = join op (l.map (fold f)) := rfl

abbrev Vertex (A : Type) := Σ d, Layer A d

def relabel (f : A → B) (v : Vertex A) : Vertex B := ⟨v.1,subst f v.2⟩

def symbol : Vertex A → A ⊕ Bool
  | ⟨0,a⟩ => .inl a
  | ⟨_+1,v⟩ => .inr v.1

def kids : Vertex A → Multiset (Vertex A)
  | ⟨0,_⟩ => 0
  | ⟨d+1,v⟩ => v.2.map (Sigma.mk d)

theorem step {u v : Vertex A} (h : v ∈ kids u) : v.1 + 1 = u.1 := by
  obtain ⟨_|d,u⟩ := u
  · simp [kids] at h
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
  rfl

theorem input {v : Vertex A} {i : A} (h : symbol v = .inl i) :
    v = ⟨0,tip i⟩ := by
  obtain ⟨_|d,v⟩ := v
  · exact congrArg (fun a : A => (⟨0,tip a⟩ : Vertex A)) (Sum.inl.inj h)
  cases h

theorem ext {u v : Vertex A} (l : u.1 = v.1) (a : symbol u = symbol v)
    (b : kids u = kids v) : u = v := by
  obtain ⟨d,u⟩ := u
  obtain ⟨e,v⟩ := v
  change d = e at l
  subst e
  apply congrArg (Sigma.mk d)
  cases d with
  | zero => exact Sum.inl.inj a
  | succ d =>
    have h : Function.Injective (Sigma.mk (β := Layer A) d) := by
      intro x y p
      cases p
      rfl
    exact Prod.ext (Sum.inr.inj a) (Multiset.map_injective h b)

theorem symbol_relabel (f : A → B) (u : Vertex A) :
    symbol (relabel f u) = Sum.map f id (symbol u) := by
  obtain ⟨_|d,u⟩ := u <;> rfl

theorem kids_relabel (f : A → B) (u : Vertex A) :
    kids (relabel f u) = (kids u).map (relabel f) := by
  obtain ⟨_|d,u⟩ := u
  · simp [kids,relabel]
  obtain ⟨o,l⟩ := u
  change _ = (l.map (Sigma.mk d)).map (relabel f)
  change (l.map (subst f)).map (Sigma.mk d) = _
  rw [Multiset.map_map,Multiset.map_map]
  rfl

theorem fold_kids [CommSemiring R] (f : A → R) (u : Vertex A) :
    fold f u.2 = Sum.elim f (fun b => join b ((kids u).map fun z => fold f z.2))
      (symbol u) := by
  obtain ⟨_|d,u⟩ := u
  · rfl
  rw [kids,Multiset.map_map]
  rfl

end Tree

end TensorFrontier.Hom.Rectangular
