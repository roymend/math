import TensorFrontier.ExpandBlocks

/-!
# Exact agreement with the padded game representation
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness Tabulate

namespace Game
variable {D n : ℕ} {X Y : Type} (G : Game D n X Y)

def param (u v n : ℕ) : Parameter :=
  (write (Fin.last u) (bits (n-1)), bits v)

theorem padded_word (a b c u v : ℕ) :
    materialize u v (addresses a b c) tile n (bits (n-1)) G.rows =
    G.word a b c (param u v n) := by
  rw [word,range_pair]
  simp only [symm_apply_apply,flat_idx,map_idx,materialize,addr_length,cell,
    rows,List.flatMap_map,outputRow,expand,tile,List.map_map,Function.comp_def,
    param,Nat.mul_assoc]
  rfl

theorem scaled (u v : ℕ) (hn : 0 < n) :
    low (param u v n) = (((u:ℝ)+1)/(v+1))*n := by
  have e (d : ℕ) : numeral (bits d) = d+1 := congrArg (·+1) (read_bits d)
  simp only [low,param,Tabulate.product,e,Nat.sub_add_cancel hn]
  push_cast
  ring

theorem expand_time [Fintype X] [Fintype Y] (a b c u v : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ t ≤ timeBound (2*(addresses a b c).length+2) 1 G.raw.length,
      (machine u v (addresses a b c) tile).eval t G.raw =
        some (G.word a b c (param u v n)) := by
  have ne : addresses a b c ≠ [] := by
    intro h
    have len := addr_length a b c
    rw [h,List.length_nil] at len
    exact (Nat.mul_pos (Nat.mul_pos ha hb) hc).ne len
  rw [← G.padded_word]
  exact linear _ _ _ _ ne _ _ _

end Game

end TensorFrontier.Cubic.Parity.Projection
