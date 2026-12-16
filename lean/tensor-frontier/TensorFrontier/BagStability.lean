import TensorFrontier.SeparateSupports
import Mathlib.Algebra.Group.Prod

/-!
# Combining row and column stabilizers

The support of the child multiset also supports its sum or product.
The logical comparison uses the entire multiset, before applying
the gate operation.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

variable {n m d l t : ℕ} {F : Type} {U : Finset (Fin n)} {V : Finset (Fin m)}
  {B : Multiset (Value n m F)}

def move (p : Moves n m) (v : Value n m F) : Value n m F := fun X => atMove X p v

theorem move_inputs (X : Counting.Table n m) (p r : Moves n m) :
    inputs (B.map (move r)) X p = inputs B X (p*r) := by
  rw [inputs,Multiset.map_map]
  rfl

theorem stable (a : Holds (rows n m F).bag U B) (b : Holds (cols n m F).bag V B) :
    Stable U V B := by
  intro X p r e
  let q := p⁻¹ * r
  have l (i) (hi : i ∈ U) : q.1 i = i := by
    change p.1.symm (r.1 i) = i
    rw [← e.1 i hi,Equiv.symm_apply_apply]
  have t (i) (hi : i ∈ V) : q.2 i = i := by
    change p.2.symm (r.2 i) = i
    rw [← e.2 i hi,Equiv.symm_apply_apply]
  have f : B.map (move q) = B := by
    have s := congrArg ((cols n m F).bag.move (fun _ => q.2)) (a _ l)
    rw [b _ t] at s
    unfold Sym.Action.bag at s
    dsimp only at s
    rw [Multiset.map_map] at s
    exact s
  have w := move_inputs (B := B) X p q
  rwa [f,show p*q = r from mul_inv_cancel_left p r] at w

variable [Field F]

def merge (b : Bool) (B : Multiset (Value n m F)) : Value n m F :=
  fun X => join b (B.map (fun v => v X))

theorem merge_local (a : U.card ≤ l) (b : V.card ≤ t) (room : 3*(l+t) ≤ d)
    (s : Stable U V B) (all : ∀ v ∈ B, Visible d l t v) (op : Bool) :
    Local d U V (merge op B) :=
  fun h => congrArg (join op) (compare_gate a b room s all h)

theorem row_merge (a : Holds (rows n m F).bag U B) (op : Bool) :
    Holds (rows n m F) U (merge op B) := by
  intro p e
  funext X
  apply congrArg (join op)
  have t := congrArg (fun s : Multiset (Value n m F) => s.map (fun v => v X)) (a p e)
  simp only [Sym.Action.bag,Multiset.map_map] at t
  exact t

theorem col_merge (a : Holds (cols n m F).bag V B) (op : Bool) :
    Holds (cols n m F) V (merge op B) := by
  intro p e
  funext X
  apply congrArg (join op)
  have t := congrArg (fun s : Multiset (Value n m F) => s.map (fun v => v X)) (a p e)
  simp only [Sym.Action.bag,Multiset.map_map] at t
  exact t

end TensorFrontier.Hom.Rectangular
