import TensorFrontier.EdgePasses

/-!
# A quadratic time bound including the copied header
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Hardness.Rows.Rule

variable {I H M R B : Type} (P : Rule M R B) (head : H → B) (label : I → M)

def record (cols : List (Col I)) (x : I) : List (Tag M) :=
  .inl (label x) :: cols.map (fun f => .inr (f x))

def word (header : List H) (cols : List (Col I)) (l : List I) :=
  Sweeper.input header (l.flatMap (record label cols))

theorem size (cols : List (Col I)) (l : List I) :
    (l.flatMap (record label cols)).length = l.length * (cols.length+1) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons,List.length_append,ih,record,List.length_cons,List.length_map,
      Nat.succ_mul]
    omega

theorem init (l : List I) (cols : List (Col I)) :
    (l.flatMap (record label cols)).map loadCell = start label cols [] l := by
  simp [record,start,group,digits,loadCell,List.map_flatMap,Function.comp_def]

theorem limit (a b k : ℕ) :
    (1 + a * (4+2*b)) * (a*(b+1)+1) + 1 + k ≤ timeBound 5 2 (k + a*(b+1)) := by
  let t := k+a*(b+1)+1
  have p : 1 + a*(4+2*b) ≤ 4*t := by
    dsimp [t]
    rw [Nat.mul_add a 4, ← Nat.mul_assoc a 2, Nat.mul_comm a 2, Nat.mul_assoc 2,
      Nat.mul_succ a b]
    rw [Nat.mul_comm a 4]
    omega
  have q : a*(b+1)+1 ≤ t := by dsimp [t];omega
  have w := Nat.mul_le_mul p q
  rw [Nat.mul_assoc] at w
  have r : 1+k ≤ t*t := by
    apply le_trans (show 1+k ≤ t by dsimp [t];omega)
    exact Nat.le_mul_of_pos_left t (by dsimp [t];omega)
  change _ ≤ 5*t^2
  rw [Nat.pow_two]
  omega

variable [Fintype H] [Fintype M] [Fintype R]

theorem quadratic (header : List H) (cols : List (Col I)) (l : List I) :
    ∃ t ≤ timeBound 5 2 (word label header cols l).length,
      (P.sweeper head).machine.eval t (word label header cols l) =
        some (header.map head ++ P.answer label cols [] l) := by
  let body := l.flatMap (record label cols)
  have h := P.all head label cols [] l
  rw [← init] at h
  have hg : (P.sweeper head).Computes (1 + l.length * (4+2*cols.length))
      (P.sweeper head).start (body.map (P.sweeper head).read) (P.answer label cols [] l) := h
  refine ⟨_,?_,(P.sweeper head).eval (head := header) hg⟩
  simp only [word,Sweeper.input,List.length_append,List.length_map,size]
  exact limit _ _ _

end TensorFrontier.Cubic.Hardness.Rows.Rule
