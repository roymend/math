import TensorFrontier.EdgeRows

/-!
# Forward sweep to find the active record and its last unprocessed bit
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Hardness.Rows.Rule

variable {I H M R B : Type} (P : Rule M R B) (head : H → B) (label : I → M)

theorem cons {q p r : State M R} {a b : Cell M} {x y : List (Cell M)} {u v : List B}
    (h : P.act q a = (p,b,u)) (tail : (P.sweeper head).scan p x = (r,y,v)) :
    (P.sweeper head).scan q (a :: x) = (r,b :: y,u ++ v) := by
  have e : (P.sweeper head).act q a = (p,b,u) := h
  simp only [Sweeper.scan, e, tail]

theorem idle {q : State M R} {x : List (Cell M)} (h : ∀ c ∈ x, P.act q c = (q,c,[])) :
    (P.sweeper head).scan q x = (q,x,[]) := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    exact P.cons head (h a (by simp)) (ih fun c hc => h c (by simp [hc]))

theorem skip (past : Bool) (row : Option M) (z : Option Pair) (xs ys : List (Col I))
    (e : I → Pair) (l : List I) (good : past = true ∨ row ≠ none) :
    (P.sweeper head).scan (.seek row false z) (group label past xs ys e l) =
      (.seek row false z, group label past xs ys e l,[]) := by
  apply P.idle
  intro c hc
  obtain ⟨i,-,hi⟩ := List.mem_flatMap.mp hc
  simp only [List.mem_cons,List.mem_append,digits,List.mem_map] at hi
  rcases hi with rfl | ⟨f,-,rfl⟩ | ⟨f,-,rfl⟩
  · cases row <;> cases past <;> first | rfl | simp at good
  · cases row <;> rfl
  · cases row <;> rfl

theorem seek_tail (m : M) (z : Option Pair) (xs ys : List (Col I)) (e : I → Pair)
    (l : List I) :
    ∃ b, (P.sweeper head).scan (.seek (some m) true z) (group label false xs ys e l) =
      (.seek (some m) b z, group label false xs ys e l,[]) := by
  cases l with
  | nil => exact ⟨true,rfl⟩
  | cons i l =>
    refine ⟨false,?_⟩
    have h := P.skip head label false (some m) z xs ys e (i::l) (Or.inr (by simp))
    exact h

theorem seek_bits (m : M) (x : I) (z : Option Pair) (f : Col I) (xs : List (Col I)) :
    (P.sweeper head).scan (.seek (some m) true z) (digits x false (xs ++ [f])) =
      (.seek (some m) true (some (f x)), digits x false (xs ++ [f]),[]) := by
  induction xs generalizing z with
  | nil => rfl
  | cons a l ih =>
    exact P.cons head (q := .seek (some m) true z) (a := .bit (a x) false)
      (b := .bit (a x) false) (u := []) rfl (ih (some (a x)))

theorem seek_done (m : M) (x : I) (z : Option Pair) (ys : List (Col I)) :
    (P.sweeper head).scan (.seek (some m) true z) (digits x true ys) =
      (.seek (some m) true z, digits x true ys,[]) := by
  apply P.idle
  intro c hc
  obtain ⟨f,-,rfl⟩ := List.mem_map.mp hc
  rfl

theorem seek (x : I) (pre post : List I) (xs ys : List (Col I)) {z : Option Pair}
    (h : (P.sweeper head).scan (.seek (some (label x)) true none) (digits x false xs) =
      (.seek (some (label x)) true z, digits x false xs,[])) :
    ∃ b, (P.sweeper head).scan (.seek none false none) (pending label x xs ys pre post) =
      (.seek (some (label x)) b z, pending label x xs ys pre post,[]) := by
  let e := fun i => agree x i ys
  obtain ⟨b,tail⟩ := P.seek_tail head label (label x) z xs ys e post
  have hs := (P.sweeper head).join h (P.seek_done head (label x) x z ys)
  have hm := P.cons head (q := .seek none false none)
    (a := .mark (label x) false (e x)) (b := .mark (label x) false (e x))
    (u := []) rfl ((P.sweeper head).join hs tail)
  exact ⟨b, (P.sweeper head).join
    (P.skip head label true none none xs ys e pre (Or.inl rfl)) hm⟩

end TensorFrontier.Cubic.Hardness.Rows.Rule
