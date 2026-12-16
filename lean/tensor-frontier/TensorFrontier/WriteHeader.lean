import TensorFrontier.RepeatTable

/-!
# Writing the expanded size and binary fields
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Tabulate

variable {E S Z : Type} [Fintype E]
    (a d : ℕ) (tags : List S) (field : S → E → List Z)

theorem binary (k : ℕ) (q : Fin (a+1)) (s : Binary) (r : List (Raw E)) :
    execute a d tags field (k+1+s.length) (.header q) []
      (s.map .bit ++ .headerEnd :: r) =
    (execute a d tags field k (.next 0) [] r).map
      ((number true (write q s) ++ number false (bits d)) ++ ·) := by
  induction s generalizing q with
  | nil => simp [step,instructions,write]
  | cons b bs ih =>
    rw [List.length_cons,← Nat.add_assoc,step]
    simp only [List.map_cons,List.cons_append,List.head?_cons,
      List.tail_nil,List.tail_cons,instructions,List.nil_append]
    rw [ih]
    simp [number,write,Function.comp_def]

theorem unary (k : ℕ) (n : ℕ) (r : List (Raw E)) :
    execute a d tags field (k+n) (.header (Fin.last a)) []
      (List.replicate n .count ++ r) =
    (execute a d tags field k (.header (Fin.last a)) [] r).map
      (List.replicate (n*tags.length) (.inl none) ++ ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, List.replicate_succ,step]
    simp only [List.cons_append,List.head?_cons,
      List.tail_nil,List.tail_cons,instructions,List.nil_append]
    rw [ih,Nat.succ_mul,Nat.add_comm (n*tags.length),List.replicate_add]
    simp only [Option.map_map,Function.comp_def,List.append_assoc]

end TensorFrontier.Cubic.Hardness.Tabulate
