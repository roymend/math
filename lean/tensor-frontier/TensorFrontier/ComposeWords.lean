import TensorFrontier.WordSteps
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-!
# Composition of two polynomial-time word computations

During the first computation the left stack has a second region
below its working cells. This region holds the emitted output in
reverse order. A round trip to the boundary and back is sufficient
to insert a new batch there. When the first computation halts,
discard both working stacks and reverse the buffer for the second.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Machine

variable {A B C : Type} (M : Machine A B) (N : Machine B C)

inductive Tape
  | work (x : M.Cell)
  | parked (x : M.Cell)
  | next (x : N.Cell)
  deriving Fintype

inductive Phase
  | first (q : M.State)
  | store (p : M.State) (σ : M.Key)
  | undo (p : M.State)
  | clearLeft
  | clearRight
  | reverse
  | second (p : N.State)
  deriving Fintype

def see : Option (Tape M N) → Option M.Cell
  | some (.work x) => some x
  | _ => none

def readNext : Option (Tape M N) → Option N.Cell
  | some (.next x) => some x
  | _ => none

def keep : Option (Tape M N) → List (Tape M N)
  | some (.work _) => []
  | x => x.toList

def emit (σ : M.Key) : List B :=
  match M.transition σ.1 σ.2.1 σ.2.2 with
  | none => []
  | some (_,_,_,w) => w

def buf (o : List B) := ((o.map N.read).reverse.map (Tape.next (M := M) (N := N)))

def move (s : Phase M N) (l r : Option (Tape M N)) :
    Option (Phase M N × List (Tape M N) × List (Tape M N) × List C) :=
    match s with
    | .first q =>
      let u := see M N l
      let v := see M N r
      match M.transition q u v with
      | none => some (.clearLeft,l.toList,r.toList,[])
      | some (p,x,y,_) => some (.store p (q,u,v),
          x.map (.work ·) ++ keep M N l,y.map (.work ·),[])
    | .store p σ =>
      match l with
      | some (.work x) => some (.store p σ,[],.parked x :: r.toList,[])
      | _ => some (.undo p,buf M N (M.emit σ) ++ l.toList,r.toList,[])
    | .undo p =>
      match r with
      | some (.parked x) => some (.undo p,.work x :: l.toList,[],[])
      | _ => some (.first p,l.toList,r.toList,[])
    | .clearLeft =>
      match l with
      | some (.work _) => some (.clearLeft,[],r.toList,[])
      | _ => some (.clearRight,l.toList,r.toList,[])
    | .clearRight =>
      match r with
      | some _ => some (.clearRight,l.toList,[],[])
      | none => some (.reverse,l.toList,[],[])
    | .reverse =>
      match l with
      | some x => some (.reverse,[],x :: r.toList,[])
      | none => some (.second N.start,[],r.toList,[])
    | .second p =>
      (N.transition p (readNext M N l) (readNext M N r)).map fun (p',x,y,w) =>
        (.second p',x.map (.next ·),y.map (.next ·),w)

variable [Fintype A] [Fintype B] [Fintype C]

def pipe : Machine A C where
  State := Phase M N
  Cell := Tape M N
  start := .first M.start
  read a := .work (M.read a)
  transition := move M N

def drive (t : ℕ) (p : Phase M N) (l r : List (Tape M N)) :=
  (pipe M N).run t p l r

theorem drive_step (t : ℕ) (p : Phase M N) (l r : List (Tape M N)) :
    drive M N (t+1) p l r =
    match move M N p l.head? r.head? with
    | none => some []
    | some (q,u,v,w) => (drive M N t q (u ++ l.tail) (v ++ r.tail)).map (w ++ ·) := by
  change (pipe M N).run (t+1) p l r = _
  simp only [run, pipe, drive]
  rcases move M N p l.head? r.head? with _|⟨q,u,v,w⟩ <;> rfl

end TensorFrontier.Cubic.Hardness.Machine
