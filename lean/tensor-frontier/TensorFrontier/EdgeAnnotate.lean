import TensorFrontier.EdgeCounts

/-!
# First computation on the list of edges

For every edge, count incident edges and earlier incident edges at
both endpoints. Copy the two identifier strings unchanged.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

abbrev Labeled (D : ℕ) (M : Type) := M × Summary D

def annotate (D : ℕ) (M : Type) : Rule M (Summary D) (Letter (Labeled D M)) where
  seed := (pack D 0 0,pack D 0 0)
  add := accumulate
  emit m r _ _ focus := if focus then [.inr (.inl (m,r))] else []
  digit b := [.inr (.inr b)]
  finish := []

variable {I M : Type} {n w D : ℕ} {X Y : Type}

theorem components (past : Bool) (e : I → Pair) (l : List I) (r : Summary D) :
    (annotate D M).fold past e l r =
      (tally past (fun i => (e i).1) l r.1,tally past (fun i => (e i).2) l r.2) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Rule.fold,annotate,List.foldr_cons,tally] at ih ⊢
    rw [ih]
    rfl

def data (D : ℕ) (G : Graph n w X Y) (x : Fin n) : Labeled D (X → Y) :=
  (G.map x,info D G.dst x,info D G.src x)

theorem summary (D : ℕ) (G : Graph n w X Y) (x : Fin n) (pre post : List (Fin n))
    (h : pre ++ x :: post = List.finRange n) :
    (annotate D (X → Y)).result x (cols G) pre post = (data D G x).2 := by
  simp only [Rule.result,components,bits_match]
  exact Prod.ext (correct_count G.dst x pre post h) (correct_count G.src x pre post h)

theorem no_output (D : ℕ) (G : Graph n w X Y) (m : X → Y) (r : Summary D)
    (e : Fin n → Pair) (l : List (Fin n)) :
    (annotate D (X → Y)).ordinary G.map m r e l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem item (D : ℕ) (G : Graph n w X Y) (x : Fin n) (pre post : List (Fin n))
    (h : pre ++ x :: post = List.finRange n) :
    (annotate D (X → Y)).output G.map x pre post (cols G) =
      (Rule.record (data D G) (cols G) x).map Sum.inr := by
  simp only [Rule.output,no_output,summary D G x pre post h,List.nil_append]
  simp [Rule.copyBits,annotate,Rule.record,data,List.map_map,Function.comp_def,
    List.flatMap_def]
  generalize cols G = xs
  induction xs with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem expanded (D : ℕ) (G : Graph n w X Y) (pre post : List (Fin n))
    (h : pre ++ post = List.finRange n) :
    (annotate D (X → Y)).answer G.map (cols G) pre post =
      (post.flatMap (Rule.record (data D G) (cols G))).map Sum.inr := by
  induction post generalizing pre with
  | nil => rfl
  | cons i l ih =>
    rw [Rule.answer,item D G i pre l h,ih (pre ++ [i]) (by simpa using h),List.flatMap_cons,
      List.map_append]

theorem annotation_time [Fintype X] [Fintype Y] [DecidableEq X] (D : ℕ) (G : Graph n w X Y) :
    ∃ t ≤ timeBound 5 2 (encode G G.map).length,
      ((annotate D (X → Y)).sweeper Sum.inl).machine.eval t (encode G G.map) =
        some (encode G (data D G)) := by
  obtain ⟨t,ht,h⟩ := (annotate D (X → Y)).quadratic Sum.inl G.map (header n) (cols G)
    (List.finRange n)
  rw [expanded D G _ _ rfl] at h
  exact ⟨t,ht,h⟩

end TensorFrontier.Cubic.Parity.Projection.EdgeList
