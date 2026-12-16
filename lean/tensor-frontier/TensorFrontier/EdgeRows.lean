import TensorFrontier.EdgeExecution

/-!
# A pairwise comparison machine for records with two binary identifiers

Each record stores a label and a string of pairs of bits. For every row,
the machine compares both identifiers with those in every record. A
finite summary and the output format can be chosen independently.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Hardness.Rows

abbrev Pair := Bool × Bool
abbrev Tag (M : Type) := M ⊕ Pair

def same (x y : Pair) : Pair := (decide (x.1 = y.1), decide (x.2 = y.2))
def both (x y : Pair) : Pair := (x.1 && y.1, x.2 && y.2)
def ok : Pair := (true,true)

structure Rule (M R B : Type) where
  seed : R
  add : Bool → Pair → R → R
  emit : M → R → M → Pair → Bool → List B
  digit : Pair → List B
  finish : List B

inductive Cell (M : Type)
  | mark (m : M) (past : Bool) (agree : Pair)
  | bit (b : Pair) (seen : Bool)
  deriving Fintype

inductive State (M R : Type)
  | seek (row : Option M) (here : Bool) (last : Option Pair)
  | compare (m : M) (b : Pair) (matchBits : Option Pair)
  | gather (m : M) (s : R)
  | write (m : M) (s : R) (before here : Bool)
  | back
  deriving Fintype

variable {H M R B : Type}

def loadCell : Tag M → Cell M
  | .inl m => .mark m false ok
  | .inr b => .bit b false

namespace Rule
variable (P : Rule M R B)

def act : State M R → Cell M → State M R × Cell M × List B
  | .seek none _ _, .mark m false e => (.seek (some m) true none, .mark m false e, [])
  | .seek row _ z, .mark m past e => (.seek row false z, .mark m past e, [])
  | .seek row true _, .bit b false => (.seek row true (some b), .bit b false, [])
  | .compare m b none, .bit x false => (.compare m b (some (same b x)), .bit x true, [])
  | .compare m b (some t), .mark a past e =>
      (.compare m b none, .mark a past (both t e), [])
  | .gather m r, .bit x _ => (.gather m r, .bit x false, [])
  | .gather m r, .mark a past e => (.gather m (P.add past e r), .mark a past e, [])
  | .write m r before _, .mark a past e =>
      let focus := before && !past
      (.write m r (before && past) focus, .mark a (before || past) ok, P.emit m r a e focus)
  | .write m r before here, .bit x seen =>
      (.write m r before here, .bit x seen, if here then P.digit x else [])
  | q, c => (q, c, [])

def turn : State M R → Option (State M R × List B)
  | .seek none _ _ => none
  | .seek (some m) _ (some b) => some (.compare m b none, [])
  | .seek (some m) _ none => some (.gather m P.seed, [])
  | .compare .. => some (.seek none false none, [])
  | .gather m r => some (.write m r true false, [])
  | .write .. => some (.back, P.finish)
  | .back => some (.seek none false none, [])

def sweeper (head : H → B) : Sweeper H (Tag M) (State M R) (Cell M) B where
  start := .seek none false none
  read := loadCell
  copy := head
  act := P.act
  turn := P.turn

end Rule

variable {I : Type}
abbrev Col (I : Type) := I → Pair

def digits (x : I) (seen : Bool) (xs : List (Col I)) : List (Cell M) :=
  xs.map fun f => .bit (f x) seen

def agree (x y : I) : List (Col I) → Pair
  | [] => ok
  | f::fs => both (same (f x) (f y)) (agree x y fs)

def group (label : I → M) (past : Bool) (xs ys : List (Col I)) (e : I → Pair) (l : List I) :
    List (Cell M) :=
  l.flatMap fun i => Cell.mark (label i) past (e i) :: (digits i false xs ++ digits i true ys)

def start (label : I → M) (cols : List (Col I)) (pre post : List I) :=
  group label true cols [] (fun _ => ok) pre ++ group label false cols [] (fun _ => ok) post

def pending (label : I → M) (x : I) (xs ys : List (Col I)) (pre post : List I) :=
  let e := fun i => agree x i ys
  group label true xs ys e pre ++ group label false xs ys e (x :: post)

end TensorFrontier.Cubic.Hardness.Rows
