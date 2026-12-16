import TensorFrontier.ScanTable

/-!
# Each local address costs two traversals of one row
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Tabulate

variable {E S Z : Type} [Fintype E]
    (a d : ℕ) (tags : List S) (field : S → E → List Z)

theorem pass (k : ℕ) (i : Fin (tags.length+1))
    {s : S} {ss : List S} (active : tags.drop i.val = s :: ss)
    (row : List E) (r : List (Raw E)) :
    execute a d tags field (k+2*(row.length+1)) (.next i) [] (line row ++ r) =
    (execute a d tags field k (.next (if ss.isEmpty then 0 else addr i)) []
      (if ss.isEmpty then r else line row ++ r)).map (row.flatMap (expand field s) ++ ·) := by
  have e : k+2*(row.length+1) =
      k+1+((row.map Raw.cell).reverse).length+1+row.length := by
    simp
    omega
  rw [e,line,List.append_assoc,forward _ _ _ _ _ _ active,List.append_nil,step]
  simp only [List.cons_append,List.nil_append,List.head?_cons,List.tail_cons,
    instructions,active]
  cases h : ss.isEmpty <;>
    simp only [Bool.false_eq_true,↓reduceIte, Machine.keep_top,List.nil_append,
      List.cons_append] <;>
    rw [backward] <;> simp

omit [Fintype E] in
theorem next_tags (i : Fin (tags.length+1)) {s : S} {ss : List S}
    (active : tags.drop i.val = s :: ss) : tags.drop (addr i).val = ss := by
  have h : i.val < tags.length := by
    have l := congrArg List.length active
    rw [List.length_drop,List.length_cons] at l
    omega
  simp only [addr,h,↓reduceDIte]
  rw [← List.drop_drop,active]
  rfl

end TensorFrontier.Cubic.Hardness.Tabulate
