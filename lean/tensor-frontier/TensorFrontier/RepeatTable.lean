import TensorFrontier.OnePass

/-!
# Exact time and output for the complete body of a table
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Tabulate

variable {E S Z : Type} [Fintype E]
    (a d : ℕ) (tags : List S) (field : S → E → List Z)

def outputRow (row : List E) := tags.flatMap fun s => row.flatMap (expand field s)

theorem passes (k : ℕ) (i : Fin (tags.length+1))
    {s : S} {ss : List S} (active : tags.drop i.val = s :: ss)
    (row : List E) (r : List (Raw E)) :
    execute a d tags field (k+(ss.length+1)*(2*(row.length+1))) (.next i) [] (line row ++ r) =
    (execute a d tags field k (.next 0) [] r).map (outputRow (s :: ss) field row ++ ·) := by
  induction ss generalizing s i with
  | nil => simpa [outputRow] using pass a d tags field k i active row r
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc,pass _ _ _ _ _ _ active]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [ih _ (next_tags _ i active)]
    simp [outputRow,Function.comp_def]

theorem table (pos : tags ≠ []) (rows : List (List E)) :
    execute a d tags field (1+(rows.flatMap line).length*(2*tags.length))
        (.next 0) [] (rows.flatMap line) = some (rows.flatMap (outputRow tags field)) := by
  induction rows with
  | nil =>
    cases tags with
    | nil => contradiction
    | cons s ss => simp [step,instructions]
  | cons row rows ih =>
    obtain ⟨s,ss,eq⟩ := List.exists_cons_of_ne_nil pos
    have act : tags.drop (0 : Fin (tags.length+1)).val = s :: ss := eq
    have e : 1+((row :: rows).flatMap line).length*(2*tags.length) =
        (1+(rows.flatMap line).length*(2*tags.length))+(ss.length+1)*(2*(row.length+1)) := by
      rw [List.flatMap_cons,List.length_append,Nat.add_mul,Nat.add_comm _ ((rows.flatMap line).length * _),
        ← Nat.add_assoc]
      congr 1
      rw [line,List.length_append,List.length_map,List.length_singleton,eq,List.length_cons]
      ac_rfl
    rw [e,List.flatMap_cons,passes _ _ _ _ _ _ act,ih,eq]
    rfl

end TensorFrontier.Cubic.Hardness.Tabulate
