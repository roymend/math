import TensorFrontier.EdgeHits

/-!
# Saturating finite counters for a degree and a port
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

abbrev Count (D : ℕ) := Fin (D+1) × Fin (D+1)
abbrev Summary (D : ℕ) := Count D × Count D

def cap (D a : ℕ) : Fin (D+1) := ⟨min a D,by omega⟩
def pack (D a b : ℕ) : Count D := (cap D a,cap D b)

variable {I M : Type} {n w D : ℕ}

def tick (past matchBit : Bool) (r : Count D) : Count D :=
  if matchBit then (cap D (r.1.val+1),if past then cap D (r.2.val+1) else r.2) else r

def accumulate (past : Bool) (e : Pair) (r : Summary D) : Summary D :=
  (tick past e.1 r.1,tick past e.2 r.2)

def tally (past : Bool) (p : I → Bool) (l : List I) (r : Count D) :=
  l.foldr (fun i s => tick past (p i) s) r

theorem cap_succ (a : ℕ) : cap D ((cap D a).val+1) = cap D (a+1) := by
  apply Fin.ext
  simp only [cap]
  omega

theorem packed (past : Bool) (p : I → Bool) (l : List I) (a b : ℕ) :
    tally past p l (pack D a b) =
    pack D (a + hits p l) (if past then b + hits p l else b) := by
  induction l with
  | nil => simp [tally,hits]
  | cons i l ih =>
    change tick past (p i) (tally past p l (pack D a b)) = _
    rw [ih]
    cases past <;> cases h : p i <;>
      simp [tick,pack,hits,h,cap_succ,Nat.add_assoc]

def stats (p : I → Bool) (pre post : List I) : Count D :=
  tally true p pre (tally false p post (pack D 0 0))

theorem hit_pair (p : I → Bool) (pre post : List I) :
    stats (D := D) p pre post = pack D (hits p (pre ++ post)) (hits p pre) := by
  simp only [stats,packed,hits,List.filter_append,List.length_append]
  simp [Nat.add_comm]

def info (D : ℕ) (f : Fin n → Address w) (x : Fin n) :=
  pack D (degree f (f x)) (Ports.order f x)

theorem correct_count (f : Fin n → Address w) (x : Fin n) (pre post : List (Fin n))
    (h : pre ++ x :: post = List.finRange n) :
    stats (D := D) (fun y => decide (f x = f y)) pre (x::post) = info D f x := by
  rw [hit_pair,h,all_hits,earlier_hits f x pre post h]
  rfl

end TensorFrontier.Cubic.Parity.Projection.EdgeList
