import TensorFrontier.EdgeSeek

/-!
# The reverse sweep incorporates one more bit of each comparison
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Hardness.Rows.Rule

variable {I H M R B : Type} (P : Rule M R B) (head : H → B) (label : I → M)

theorem single {p q : State M R} {c d : Cell M} {u : List B} (h : P.act p c = (q,d,u)) :
    (P.sweeper head).scan p [c] = (q,[d],u) := by
  have e : (P.sweeper head).act p c = (q,d,u) := h
  simp only [Sweeper.scan,e,List.append_nil]

theorem group_cons (past : Bool) (xs ys : List (Col I)) (e : I → Pair) (i : I) (l : List I) :
    group label past xs ys e (i::l) =
      (Cell.mark (label i) past (e i) :: (digits i false xs ++ digits i true ys)) ++
        group label past xs ys e l := rfl

theorem hold (m : M) (i : I) (b : Pair) (t : Option Pair) (seen : Bool)
    (xs : List (Col I)) (h : seen = true ∨ t ≠ none) :
    (P.sweeper head).scan (.compare m b t) (digits i seen xs).reverse =
      (.compare m b t, (digits i seen xs).reverse,[]) := by
  apply P.idle
  intro c hc
  obtain ⟨f,-,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
  cases t <;> cases seen <;> first | rfl | simp at h

theorem match_group (x : I) (past : Bool) (xs ys : List (Col I)) (f : Col I) (l : List I) :
    (P.sweeper head).scan (.compare (label x) (f x) none)
      (group label past (xs ++ [f]) ys (fun i => agree x i ys) l).reverse =
    (.compare (label x) (f x) none,
      (group label past xs (f :: ys) (fun i => agree x i (f :: ys)) l).reverse, []) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let t := same (f x) (f i)
    have a := P.hold head (label x) i (f x) none true ys (Or.inl rfl)
    have b := P.hold head (label x) i (f x) (some t) false xs (Or.inr (by simp))
    have c := P.single head (p := .compare (label x) (f x) (some t))
      (q := .compare (label x) (f x) none)
      (c := .mark (label i) past (agree x i ys)) (d := .mark (label i) past (both t (agree x i ys)))
      (u := []) rfl
    have d := P.cons head (q := .compare (label x) (f x) none)
      (a := .bit (f i) false) (b := .bit (f i) true) (u := []) rfl
      ((P.sweeper head).join b c)
    have z := (P.sweeper head).join ih ((P.sweeper head).join a d)
    rw [group_cons,group_cons label past xs (f :: ys) _ i l]
    simpa only [List.reverse_append,List.reverse_cons,digits,List.map_cons,List.map_append,
      List.map_nil,List.reverse_nil,List.append_assoc,List.cons_append,List.nil_append,
      t,agree] using z

theorem match_bit (x : I) (pre post : List I) (xs ys : List (Col I)) (f : Col I) :
    (P.sweeper head).scan (.compare (label x) (f x) none)
      (pending label x (xs ++ [f]) ys pre post).reverse =
    (.compare (label x) (f x) none,(pending label x xs (f :: ys) pre post).reverse,[]) := by
  simp only [pending,List.reverse_append]
  exact (P.sweeper head).join (P.match_group head label x false xs ys f (x::post))
    (P.match_group head label x true xs ys f pre)

end TensorFrontier.Cubic.Hardness.Rows.Rule
