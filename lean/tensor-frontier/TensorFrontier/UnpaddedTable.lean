import TensorFrontier.HeaderScale
import TensorFrontier.WordReduction

/-!
# A polynomial-time table expansion with fixed-size blocks

The input has a size in unary and binary followed by rows with
terminators. The control enumerates a fixed list of local row
addresses. A forward pass expands one row at the current address.
A backward pass returns that row to the input stack or discards
it after its final use.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Tabulate

inductive Raw (E : Type)
  | count
  | bit (b : Bool)
  | headerEnd
  | cell (x : E)
  | rowEnd
  deriving Fintype

inductive Cursor (a n : ℕ)
  | header (q : Fin (a+1))
  | next (i : Fin (n+1))
  | back (again : Bool) (i : Fin (n+1))
  deriving Fintype

variable {E S Z : Type}
abbrev Output (Z : Type) := Tag ⊕ Z

def line (l : List E) : List (Raw E) := l.map .cell ++ [.rowEnd]

def plain (n : ℕ) (s : Binary) (x : List (List E)) : List (Raw E) :=
  List.replicate n .count ++ s.map .bit ++ [.headerEnd] ++ x.flatMap line

def number (f : Bool) (s : Binary) : List (Output Z) :=
  s.map (fun b => .inl (some (f,b)))

def addr {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val < n then ⟨i.val+1,Nat.succ_lt_succ h⟩ else 0

variable (a d : ℕ) (tags : List S) (field : S → E → List Z)

def expand (i : S) (x : E) : List (Output Z) := (field i x).map .inr

def instructions (p : Cursor a tags.length) (l r : Option (Raw E)) :
    Option (Cursor a tags.length × List (Raw E) × List (Raw E) × List (Output Z)) :=
  match p with
  | .header q =>
    match r with
    | some .count => some (.header q,[],[],List.replicate tags.length (.inl none))
    | some (.bit b) => some (.header (carry q b),[],[],[.inl (some (true,digit q b))])
    | some .headerEnd => some (.next 0,[],[],number true (bits q.val) ++ number false (bits d))
    | _ => none
  | .next i =>
    match tags.drop i.val with
    | [] => none
    | s :: tail =>
      match r with
      | some (.cell x) => some (.next i, .cell x :: l.toList, [],expand field s x)
      | some .rowEnd =>
        if tail.isEmpty then some (.back false 0,l.toList,[],[])
        else some (.back true (addr i),l.toList,[.rowEnd],[])
      | _ => none
  | .back again i =>
    match l with
    | some x => some (.back again i,[],if again then x :: r.toList else r.toList,[])
    | none => some (.next i,[],r.toList,[])

variable [Fintype E]

def machine : Machine (Raw E) (Output Z) where
  Cell := Raw E
  State := Cursor a tags.length
  start := .header (Fin.last a)
  read := id
  transition := instructions a d tags field

def execute (t : ℕ) (p : Cursor a tags.length) (l r : List (Raw E)) :=
  (machine a d tags field).run t p l r

theorem step (t : ℕ) (p : Cursor a tags.length) (l r : List (Raw E)) :
    execute a d tags field (t+1) p l r =
    match instructions a d tags field p l.head? r.head? with
    | none => some []
    | some (q,u,v,w) =>
      (execute a d tags field t q (u ++ l.tail) (v ++ r.tail)).map (w ++ ·) := by
  change (machine a d tags field).run (t+1) p l r = _
  simp only [Machine.run,machine,execute]
  rcases instructions a d tags field p l.head? r.head? with _|⟨q,u,v,w⟩ <;> rfl

end TensorFrontier.Cubic.Hardness.Tabulate
