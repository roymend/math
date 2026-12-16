import TensorFrontier.ExpandIndex
import TensorFrontier.TableProgram

/-!
# A game table with one entry per pair of edges

The input carries the projections and ordinary incidence data, once
per pair of edges. Only the number of edges is in the header.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness Tabulate
variable {n D a b c : ℕ} {X Y Z : Type}

theorem map_idx (f : Fin (n*a*b*c) → Z) :
    (List.finRange (n*a*b*c)).map f =
      (List.finRange n).flatMap fun e => (addresses a b c).map fun x => f (idx e x) := by
  rw [range_pair,flat_pair,flat_pair]
  simp [addresses,idx, List.map_flatMap,Function.comp_def]

theorem flat_idx (f : Fin (n*a*b*c) → List Z) :
    (List.finRange (n*a*b*c)).flatMap f =
      (List.finRange n).flatMap fun e => (addresses a b c).flatMap fun x => f (idx e x) := by
  rw [List.flatMap_def,map_idx]
  simp [List.flatMap_def,List.flatten_flatten,Function.comp_def]

namespace Game
variable (G : Game D n X Y)

def rows := (List.finRange n).map fun e => (List.finRange n).map fun f => G.view e f

def raw := plain n (bits (n-1)) G.rows

abbrev Tile (D : ℕ) (X Y : Type) (a b c : ℕ) :=
  Bool × Address a b c × Address a b c × View D X Y

def tile (x : Address a b c) (v : View D X Y) : List (Tile D X Y a b c) :=
  (addresses a b c).map fun y => (v.1 && decide (x = y),x,y,v)

theorem cell (e f : Fin n) (x y : Address a b c) :
    G.entry a b c (idx e x) (idx f y) =
    .inr ((G.view e f).1 && decide (x = y),x,y,G.view e f) := by
  have eq : idx e x = idx f y ↔ e = f ∧ x = y := by
    rw [← (splitIndex n a b c).injective.eq_iff,split_idx,split_idx,Prod.mk.injEq]
  simp [entry,split_idx,view,eq]

end Game

end TensorFrontier.Cubic.Parity.Projection
