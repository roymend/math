import TensorFrontier.ComposeWords

/-!
# The second pass on the buffered word
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Machine

variable {A B C : Type} (M : Machine A B) (N : Machine B C)
    [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem keep_top {X : Type} (xs : List X) : xs.head?.toList ++ xs.tail = xs := by
  cases xs <;> rfl

omit [Fintype A] [Fintype B] [Fintype C] in
theorem seeNext (l : List N.Cell) :
    readNext M N (l.map .next).head? = l.head? := by
  cases l <;> rfl

omit [Fintype A] [Fintype B] [Fintype C] in
theorem rest {X Y : Type} (f : X → Y) (l : List X) : (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

theorem resume (t : ℕ) (p : N.State) (l r : List N.Cell) :
    drive M N t (.second p) (l.map .next) (r.map .next) = N.run t p l r := by
  induction t generalizing p l r with
  | zero => simp [drive,run]
  | succ t ih =>
    rw [drive_step,run]
    simp only [move,seeNext]
    cases e : N.transition p l.head? r.head? with
    | none => rfl
    | some a =>
      obtain ⟨p',x,y,w⟩ := a
      simp only [Option.map_some,rest,← List.map_append,ih]

theorem rewind (t : ℕ) (l r : List N.Cell) :
    drive M N (t + 1 + l.length) .reverse (l.map .next) (r.map .next) =
      N.run t N.start [] (l.reverse ++ r) := by
  induction l generalizing r with
  | nil =>
    simp only [List.length_nil, Nat.add_zero,List.map_nil,drive_step,move,
      List.head?_nil, List.tail_nil,keep_top]
    simpa using resume M N t N.start [] r
  | cons x xs ih =>
    rw [List.length_cons, ← Nat.add_assoc,drive_step]
    simp only [List.map_cons,move,List.head?_cons,List.tail_cons,List.cons_append,
      keep_top,List.nil_append]
    simpa using ih (x :: r)

end TensorFrontier.Cubic.Hardness.Machine
