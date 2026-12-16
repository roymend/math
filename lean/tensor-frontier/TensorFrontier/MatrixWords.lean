import TensorFrontier.WordMachine
import TensorFrontier.CubicNetwork
import Mathlib.Data.Nat.Digits.Defs

/-!
# A finite-alphabet encoding of graphs and positive thresholds

The header gives a unary size and two binary strings, storing the
numerator and denominator minus one. Each subsequent letter records
one matrix block and a diagonal bit. The block size is fixed for a
given problem. The port relation specifies both the destination
vertex and the reverse port.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness

variable {A B : Type} {n m : ℕ}

abbrev Parameter := Binary × Binary
abbrev Tag := Option (Bool × Bool)
abbrev Relation (A : Type) := A → A → Bool
abbrev Symbol (A : Type) := Tag ⊕ Bool × Relation A

def numeral (w : Binary) : ℕ := Nat.ofDigits 2 (w.map Bool.toNat) + 1

def low (q : Parameter) : ℝ := (numeral q.1 : ℝ) / numeral q.2

theorem low_pos (q : Parameter) : 0 < low q := by
  unfold low numeral
  positivity

def header (A : Type) (n : ℕ) (q : Parameter) : List (Symbol A) :=
  List.replicate n (.inl none) ++ q.1.map (fun b => .inl (some (true,b))) ++
    q.2.map (fun b => .inl (some (false,b)))

abbrev Blocks (A : Type) (n : ℕ) := Fin n → Fin n → Relation A

def body (M : Blocks A n) : List (Symbol A) :=
  (List.finRange (n*n)).map fun k =>
    let p : Fin n × Fin n := finProdFinEquiv.symm k
    .inr (decide (p.1 = p.2), M p.1 p.2)

def encode (q : Parameter) (M : Blocks A n) := header A n q ++ body M

def tally : Symbol A → Option Unit
  | .inl none => some ()
  | _ => none

def select (s : Bool) : Symbol A → Option Bool
  | .inl (some (b,x)) => if b = s then some x else none
  | _ => none

theorem count_size (q : Parameter) (M : Blocks A n) :
    ((encode q M).filterMap tally).length = n := by
  simp [encode,header,body,List.filterMap_map,List.filterMap_replicate,
    Function.comp_def,tally]

theorem recover (q : Parameter) (M : Blocks A n) :
    ((encode q M).filterMap (select true),(encode q M).filterMap (select false)) = q := by
  simp [encode,header,body,List.filterMap_map,List.filterMap_replicate,
    Function.comp_def,select]

theorem body_inj (M N : Blocks A n) (h : body M = body N) : M = N := by
  unfold body at h
  funext i j
  have a := List.map_inj_left.mp h (finProdFinEquiv (i,j)) (List.mem_finRange _)
  simpa only [Equiv.symm_apply_apply, Sum.inr.injEq, Prod.mk.injEq,true_and] using a

def convert (f : Bool → Relation A → Relation B) : Symbol A → Symbol B
  | .inl t => .inl t
  | .inr (b,M) => .inr (b,f b M)

theorem convert_eq (q : Parameter) (M : Blocks A n) (N : Blocks B n)
    (f : Bool → Relation A → Relation B)
    (e : ∀ i j, f (decide (i=j)) (M i j) = N i j) :
    (encode q M).map (convert f) = encode q N := by
  unfold encode
  rw [List.map_append]
  congr 1
  · simp [header,convert,Function.comp_def]
  · simp only [body,List.map_map]
    apply List.map_inj_left.mpr
    intro k _
    simp [convert,e]

end TensorFrontier.Cubic.Hardness
