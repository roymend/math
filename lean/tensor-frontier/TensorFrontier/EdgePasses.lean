import TensorFrontier.EdgeWrite

/-!
# Correctness and number of passes for all rows
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Hardness.Rows.Rule

variable {I H M R B : Type} (P : Rule M R B) (head : H → B) (label : I → M)

theorem reset (x : I) (pre post : List I) (cols : List (Col I)) {n : ℕ} {out : List B}
    (h : (P.sweeper head).Computes n (.seek none false none)
      (start label cols (pre ++ [x]) post) out) :
    (P.sweeper head).Computes (n+4) (.seek none false none) (pending label x [] cols pre post)
      (P.output label x pre post cols ++ out) := by
  let M := P.sweeper head
  obtain ⟨b,f⟩ := P.seek head label x pre post [] cols (z := none) rfl
  obtain ⟨c,w,g,e⟩ := P.write head label x pre post cols
  let tape := start label cols (pre ++ [x]) post
  have back : M.scan .back tape.reverse = (.back,tape.reverse,[]) := by
    apply P.idle
    intro x _
    cases x <;> rfl
  have h₁ : M.Computes (n+1) .back tape.reverse out :=
    .more back (r := .seek none false none) (v := []) rfl (by rw [List.reverse_reverse]; exact h)
  rw [e]
  have h₂ := Sweeper.Computes.more g (r := .back) (v := P.finish) rfl h₁
  have h₃ := Sweeper.Computes.more (P.gather head label x pre post cols)
    (r := .write (label x) (P.result x cols pre post) true false) (v := []) rfl
    (z := w ++ P.finish ++ out) (n := n+2) (by rw [List.reverse_reverse]; exact h₂)
  exact .more f (r := .gather (label x) P.seed) (v := []) rfl h₃

theorem row (x : I) (pre post : List I) (xs ys : List (Col I)) {n : ℕ} {out : List B}
    (h : (P.sweeper head).Computes n (.seek none false none)
      (start label (xs ++ ys) (pre ++ [x]) post) out) :
    (P.sweeper head).Computes (n+4+2*xs.length) (.seek none false none)
      (pending label x xs ys pre post) (P.output label x pre post (xs ++ ys) ++ out) := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil => simpa using P.reset head label x pre post ys h
  | append_singleton xs f ih =>
    obtain ⟨b,s⟩ := P.seek head label x pre post (xs ++ [f]) ys
      (P.seek_bits head (label x) x none f xs)
    have t := P.match_bit head label x pre post xs ys f
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h ⊢
    have rest := ih (f::ys) h
    rw [List.length_append,List.length_singleton,Nat.mul_succ,← Nat.add_assoc]
    refine .more s (r := .compare (label x) (f x) none) (v := []) rfl ?_
    refine .more t (r := .seek none false none) (v := []) rfl ?_
    rw [List.reverse_reverse]
    exact rest

def answer (cols : List (Col I)) (pre : List I) : List I → List B
  | [] => []
  | x :: post => P.output label x pre post cols ++ answer cols (pre ++ [x]) post

theorem all (cols : List (Col I)) (pre post : List I) :
    (P.sweeper head).Computes (1 + post.length * (4+2*cols.length)) (.seek none false none)
      (start label cols pre post) (P.answer label cols pre post) := by
  induction post generalizing pre with
  | nil =>
    have h := P.skip head label true none none cols [] (fun _ => ok) pre (Or.inl rfl)
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,start,answer]
    change (P.sweeper head).Computes 1 _ (_ ++ []) []
    rw [List.append_nil]
    exact .halt h rfl
  | cons x post ih =>
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc,answer]
    have e := P.row head label x pre post cols [] (out := P.answer label cols (pre ++ [x]) post)
      (n := 1 + post.length * (4+2*cols.length)) (by rw [List.append_nil];exact ih _)
    rw [List.append_nil] at e
    exact e

end TensorFrontier.Cubic.Hardness.Rows.Rule
