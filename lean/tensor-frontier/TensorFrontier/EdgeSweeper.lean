import TensorFrontier.WordReduction

/-!
# Finite-state sweeps of a word on two stacks

A step reads one cell, rewrites it, and emits a finite word. At the
end of each sweep the direction reverses or the computation stops.
An initial header can be copied directly to the output. The same
finite-control machine handles every length of the working word.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Hardness

structure Sweeper (H A Q C B : Type) where
  start : Q
  read : A → C
  copy : H → B
  act : Q → C → Q × C × List B
  turn : Q → Option (Q × List B)

namespace Sweeper

variable {H A Q C B : Type} (M : Sweeper H A Q C B)

def scan (q : Q) : List C → Q × List C × List B
  | [] => (q, [], [])
  | c :: cs =>
    let (p, d, w) := M.act q c
    let (r, ds, z) := scan p cs
    (r, d :: ds, w ++ z)

theorem join {p q r : Q} {x y a b : List C} {u v : List B}
    (hx : M.scan p x = (q, a, u)) (hy : M.scan q y = (r, b, v)) :
    M.scan p (x ++ y) = (r, a ++ b, u ++ v) := by
  induction x generalizing p a u with
  | nil =>
    simp only [scan, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl, rfl⟩
    simpa
  | cons c cs ih =>
    generalize f : M.scan (M.act p c).1 cs = val
    rcases val with ⟨t, ds, z⟩
    simp only [scan, f, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl, rfl⟩
    simp only [List.cons_append, scan, ih f, List.append_assoc]

theorem length {p q : Q} {x y : List C} {u : List B}
    (h : M.scan p x = (q,y,u)) : y.length = x.length := by
  induction x generalizing p y u with
  | nil => simp only [scan, Prod.mk.injEq] at h; rw [← h.2.1]
  | cons c cs ih =>
    generalize f : M.scan (M.act p c).1 cs = val
    rcases val with ⟨t,b,z⟩
    simp only [scan, f, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    simp only [List.length_cons, ih f]

/-- The list is in the order in which the next sweep will read it. -/
inductive Computes : ℕ → Q → List C → List B → Prop
  | halt {p q x y u} (h : M.scan p x = (q,y,u)) (stop : M.turn q = none) :
      Computes 1 p x u
  | more {p q r x y u v z n} (h : M.scan p x = (q,y,u)) (next : M.turn q = some (r,v))
      (rest : Computes n r y.reverse z) : Computes (n+1) p x (u ++ v ++ z)

abbrev Mode (Q : Type) := Option (Bool × Q)
abbrev Tape (H C : Type) := H ⊕ C

def sweep (q : Q) (l r : Option (Tape H C)) :
    Option (Q × List (Tape H C) × List (Tape H C) × List B × Bool) :=
  match r with
  | some (.inr c) =>
    let (p,d,w) := M.act q c
    some (p, .inr d :: l.toList, [], w, false)
  | _ => (M.turn q).map fun (p,w) => (p,l.toList,[],w,true)

def instruction (p : Mode Q) (l r : Option (Tape H C)) :
    Option (Mode Q × List (Tape H C) × List (Tape H C) × List B) :=
  match p with
  | none =>
    match r with
    | some (.inl a) => some (none,[],[],[M.copy a])
    | _ => some (some (true,M.start),[],r.toList,[])
  | some (true,q) =>
    (M.sweep q l r).map fun (s,u,v,w,t) => (some (!t,s),u,v,w)
  | some (false,q) =>
    (M.sweep q r l).map fun (s,u,v,w,t) => (some (t,s),v,u,w)

variable [Fintype H] [Fintype Q] [Fintype C]

def machine : Machine (H ⊕ A) B where
  State := Mode Q
  Cell := Tape H C
  start := none
  read := Sum.map id M.read
  transition := M.instruction

end Sweeper
end TensorFrontier.Cubic.Hardness
