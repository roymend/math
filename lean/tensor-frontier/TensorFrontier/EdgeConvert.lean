import TensorFrontier.EdgeMarks
import TensorFrontier.ExpandBlocks

/-!
# Second computation on the annotated edge list

Compare the identifiers again to produce the pair table. Equality of
edges follows from equality of the source and its local port.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

open Hardness.Tabulate

variable {D k n w : ℕ} {X Y : Type}

abbrev Meta (D : ℕ) (X Y : Type) := Labeled D (X → Y)

def view (m t : Meta D X Y) (e : Pair) : View D X Y :=
  (coincides e.2 m.2.2 t.2.2, m.1, t.1, mark e.1 m.2.1 t.2.1, mark e.2 m.2.2 t.2.2)

def tabulate (D : ℕ) (X Y : Type) : Rule (Meta D X Y) Unit (Raw (View D X Y)) where
  seed := ()
  add _ _ _ := ()
  emit m _ t e _ := [.cell (view m t e)]
  digit _ := []
  finish := [.rowEnd]

def writeHead {E : Type} : Header → Raw E
  | none => .count
  | some none => .headerEnd
  | some (some b) => .bit b

variable (G : Graph n w X Y) (hd : degreeBound G D)

theorem correct_view (x y : Fin n) :
    view (data D G x) (data D G y) (agree x y (cols G)) = (game G hd).view x y := by
  rw [bits_match]
  change (coincides (decide (G.src x = G.src y)) (info D G.src x) (info D G.src y),
    G.map x,G.map y,mark (decide (G.dst x = G.dst y)) (info D G.dst x) (info D G.dst y),
      mark (decide (G.src x = G.src y)) (info D G.src x) (info D G.src y)) = _
  rw [edge_eq G.src hd.1,mark_edge G.dst hd.2,mark_edge G.src hd.1]
  rfl

theorem other_cells (x : Fin n) (r : Unit) (l : List (Fin n)) :
    (tabulate D X Y).ordinary (data D G) (data D G x) r (fun i => agree x i (cols G)) l =
      (l.map (fun y => (game G hd).view x y)).map Raw.cell := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change Raw.cell (view (data D G x) (data D G i) (agree x i (cols G))) :: _ = _
    rw [correct_view G hd]
    exact congrArg (_ :: ·) ih

theorem no_bits (D : ℕ) (x : Fin n) :
    (tabulate D X Y).copyBits x (cols G) = [] := by
  simp [Rule.copyBits,tabulate]

theorem row (x : Fin n) (pre post : List (Fin n)) (eq : pre ++ x :: post = List.finRange n) :
    (tabulate D X Y).output (data D G) x pre post (cols G) =
      line ((List.finRange n).map (fun y => (game G hd).view x y)) := by
  rw [Rule.output]
  simp only [other_cells G hd,no_bits,List.append_nil]
  simp only [tabulate,correct_view G hd,line,← eq,List.map_append,List.map_cons,
    List.append_assoc,List.cons_append,List.nil_append]

theorem table (pre post : List (Fin n)) (eq : pre ++ post = List.finRange n) :
    (tabulate D X Y).answer (data D G) (cols G) pre post =
      post.flatMap (fun x => line ((List.finRange n).map (fun y => (game G hd).view x y))) := by
  induction post generalizing pre with
  | nil => rfl
  | cons i l ih =>
    rw [Rule.answer,row G hd i pre l eq,ih (pre ++ [i]) (by simpa using eq),List.flatMap_cons]

theorem table_time [Fintype X] [Fintype Y] [DecidableEq X] :
    ∃ t ≤ timeBound 5 2 (encode G (data D G)).length,
      ((tabulate D X Y).sweeper writeHead).machine.eval t (encode G (data D G)) =
        some (game G hd).raw := by
  obtain ⟨t,ht,h⟩ := (tabulate D X Y).quadratic writeHead (data D G) (header n) (cols G)
    (List.finRange n)
  rw [table G hd _ _ rfl] at h
  refine ⟨t,ht,?_⟩
  simpa only [encode,header,List.map_append,List.map_replicate,List.map_map,List.map_singleton,
      Function.comp_def,writeHead,Game.raw,Game.rows,plain,List.flatMap_map] using h

end TensorFrontier.Cubic.Parity.Projection.EdgeList
