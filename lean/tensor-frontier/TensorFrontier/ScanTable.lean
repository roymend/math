import TensorFrontier.UnpaddedTable

/-!
# Scanning and restoring one table row
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Tabulate

variable {E S Z : Type} [Fintype E]
    (a d : ℕ) (tags : List S) (field : S → E → List Z)

theorem backward (k : ℕ) (i : Fin (tags.length+1)) (l r : List (Raw E)) (again : Bool) :
    execute a d tags field (k+1+l.length) (.back again i) l r =
    execute a d tags field k (.next i) [] (if again then l.reverse ++ r else r) := by
  induction l generalizing r with
  | nil => simp [step, instructions,Machine.keep_top]
  | cons x xs ih =>
    rw [List.length_cons,← Nat.add_assoc,step]
    cases again
    · simpa [instructions, Machine.keep_top] using ih r
    · simpa [instructions, Machine.keep_top] using ih (x :: r)

theorem forward (k : ℕ) (i : Fin (tags.length+1))
    {s : S} {ss : List S} (active : tags.drop i.val = s :: ss)
    (l r : List (Raw E)) (row : List E) :
    execute a d tags field (k+row.length) (.next i) l (row.map .cell ++ r) =
    (execute a d tags field k (.next i) ((row.map .cell).reverse ++ l) r).map
      (row.flatMap (expand field s) ++ ·) := by
  induction row generalizing l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,← Nat.add_assoc,step]
    simp only [List.map_cons,List.cons_append,List.head?_cons,List.tail_cons,
      instructions,active,Machine.keep_top,List.nil_append]
    rw [ih]
    simp [Function.comp_def]

end TensorFrontier.Cubic.Hardness.Tabulate
