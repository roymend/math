import TensorFrontier.ResumeWord

/-!
# Clearing the first machine's working stacks
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Machine

variable {A B C : Type} (M : Machine A B) (N : Machine B C)
    [Fintype A] [Fintype B] [Fintype C]

theorem eraseRight (t : ℕ) (l r : List (Tape M N)) :
    drive M N (t+1+r.length) .clearRight l r =
    drive M N t .reverse l [] := by
  induction r with
  | nil => simp [drive_step, move,keep_top]
  | cons x xs ih =>
    rw [List.length_cons,← Nat.add_assoc,drive_step]
    simpa [move,keep_top] using ih

theorem eraseLeft (t : ℕ) (l : List M.Cell) (r : List (Tape M N)) (z : List N.Cell) :
    drive M N (t+1+l.length) .clearLeft (l.map .work ++ z.map .next) r =
    drive M N t .clearRight (z.map .next) r := by
  induction l with
  | nil => cases z <;> simp [drive_step,move,keep_top]
  | cons x xs ih =>
    rw [List.length_cons,← Nat.add_assoc,drive_step]
    simpa [move,keep_top] using ih

theorem clear (t : ℕ) (l r : List M.Cell) (o : List B) :
    drive M N (t+o.length+r.length+l.length+3) .clearLeft
      (l.map .work ++ buf M N o) (r.map .work) = N.eval t o := by
  let z := (o.map N.read).reverse
  have e : t+o.length+r.length+l.length+3 =
      t+1+z.length+1+(r.map (Tape.work (N := N) (M := M))).length+1+l.length := by
    simp [z]
    omega
  rw [e,buf,eraseLeft,eraseRight]
  simpa [eval,z] using rewind M N t z []

end TensorFrontier.Cubic.Hardness.Machine
