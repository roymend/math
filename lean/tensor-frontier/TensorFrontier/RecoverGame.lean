import TensorFrontier.GameExpansion

/-!
# Reading an ordinary game table back from its word

The size and every view are determined by the word. Thus a choice
of hidden vertex names cannot change the represented promise.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness Tabulate
variable {E : Type} {D n : ℕ} {X Y : Type}

def sizeOfEntry : Raw E → Option Unit
  | .count => some ()
  | _ => none

def extract : Raw E → Option E
  | .cell x => some x
  | _ => none

theorem flatten_rows (x : List (List E)) :
    (x.flatMap line).filterMap extract = x.flatten ∧
    (x.flatMap line).filterMap sizeOfEntry = [] := by
  induction x with
  | nil => simp
  | cons row rows ih =>
    simp only [List.flatMap_cons,List.filterMap_append,ih.1,ih.2]
    simp [line,List.filterMap_map,Function.comp_def,extract,sizeOfEntry]

theorem length_read (s : Binary) (x : List (List E)) :
    ((plain n s x).filterMap sizeOfEntry).length = n := by
  rw [plain,List.filterMap_append,(flatten_rows x).2]
  simp [sizeOfEntry,List.filterMap_map,List.filterMap_replicate,
    Function.comp_def]

theorem read_table (s : Binary) (x : List (List E)) :
    (plain n s x).filterMap extract = x.flatten := by
  rw [plain,List.filterMap_append,(flatten_rows x).1]
  simp [extract,List.filterMap_map,List.filterMap_replicate,
    Function.comp_def]

namespace Game
variable (G : Game D n X Y)

def flat (k : Fin (n*n)) :=
  let p := finProdFinEquiv.symm k
  G.view p.1 p.2

theorem read_view : G.raw.filterMap extract = (List.finRange (n*n)).map G.flat := by
  rw [raw,read_table,range_pair]
  simp [rows,flat,List.flatMap_def]

theorem recover_view {H : Game D n X Y} (h : G.raw = H.raw) (e f : Fin n) :
    G.view e f = H.view e f := by
  have eq := congrArg (List.filterMap extract) h
  rw [read_view,read_view] at eq
  simpa [flat] using List.map_inj_left.mp eq (finProdFinEquiv (e,f)) (List.mem_finRange _)

end Game

end TensorFrontier.Cubic.Parity.Projection
