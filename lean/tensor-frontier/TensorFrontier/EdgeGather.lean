import TensorFrontier.EdgeMatch

/-!
# Accumulating a fixed finite summary while resetting the markers
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Hardness.Rows.Rule

variable {I H M R B : Type} (P : Rule M R B) (head : H → B) (label : I → M)

def fold (past : Bool) (e : I → Pair) (l : List I) (s : R) :=
  l.foldr (fun i r => P.add past (e i) r) s

def result (x : I) (cols : List (Col I)) (pre post : List I) :=
  let e := fun i => agree x i cols
  P.fold true e pre (P.fold false e (x::post) P.seed)

def ready (label : I → M) (x : I) (cols : List (Col I)) (pre post : List I) :=
  let e := fun i => agree x i cols
  group label true cols [] e pre ++ group label false cols [] e (x::post)

theorem clear (m : M) (r : R) (i : I) (cols : List (Col I)) :
    (P.sweeper head).scan (.gather m r) (digits i true cols).reverse =
      (.gather m r,(digits i false cols).reverse,[]) := by
  induction cols with
  | nil => rfl
  | cons f l ih =>
    have b := P.single head (p := .gather m r) (q := .gather m r)
      (c := .bit (f i) true) (d := .bit (f i) false) (u := []) rfl
    simpa only [digits,List.map_cons,List.reverse_cons,List.nil_append] using
      (P.sweeper head).join ih b

theorem gather_group (m : M) (r : R) (past : Bool) (cols : List (Col I)) (e : I → Pair)
    (l : List I) :
    (P.sweeper head).scan (.gather m r) (group label past [] cols e l).reverse =
      (.gather m (P.fold past e l r), (group label past cols [] e l).reverse,[]) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h := P.single head (p := .gather m (P.fold past e l r))
      (q := .gather m (P.fold past e (i::l) r))
      (c := .mark (label i) past (e i)) (d := .mark (label i) past (e i)) (u := []) rfl
    have t := (P.sweeper head).join ih
      ((P.sweeper head).join (P.clear head m (P.fold past e l r) i cols) h)
    rw [group_cons,group_cons label past cols [] _ i l]
    simpa only [digits,List.map_nil,List.nil_append,List.append_nil,List.reverse_append,
      List.reverse_cons,List.append_assoc] using t

theorem gather (x : I) (pre post : List I) (cols : List (Col I)) :
    (P.sweeper head).scan (.gather (label x) P.seed)
      (pending label x [] cols pre post).reverse =
      (.gather (label x) (P.result x cols pre post),(ready label x cols pre post).reverse,[]) := by
  let e := fun i => agree x i cols
  simp only [pending,ready,List.reverse_append]
  exact (P.sweeper head).join (P.gather_group head label (label x) P.seed false cols e (x::post))
    (P.gather_group head label (label x) (P.fold false e (x::post) P.seed) true cols e pre)

end TensorFrontier.Cubic.Hardness.Rows.Rule
