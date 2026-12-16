import TensorFrontier.ClearWord

/-!
# The two sweeps needed to append to the output buffer
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Machine

variable {A B C : Type} (M : Machine A B) (N : Machine B C)
    [Fintype A] [Fintype B] [Fintype C]

theorem restore (p : M.State) (t : ℕ) (l : List (Tape M N)) (s r : List M.Cell) :
    drive M N (t+1+s.length) (.undo p) l (s.map .parked ++ r.map .work) =
    drive M N t (.first p) (s.reverse.map .work ++ l) (r.map .work) := by
  induction s generalizing l with
  | nil => cases r <;> simp [drive_step,move,keep_top]
  | cons x xs ih =>
    rw [List.length_cons,← Nat.add_assoc,drive_step]
    simpa [move,keep_top] using ih (.work x :: l)

theorem park (p : M.State) (σ : M.Key) (t : ℕ) (l : List M.Cell) (z : List N.Cell)
    (r : List (Tape M N)) :
    drive M N (t+1+l.length) (.store p σ) (l.map .work ++ z.map .next) r =
    drive M N t (.undo p) (buf M N (M.emit σ) ++ z.map .next)
      (l.reverse.map .parked ++ r) := by
  induction l generalizing r with
  | nil => cases z <;> simp [drive_step,move,keep_top]
  | cons x xs ih =>
    rw [List.length_cons,← Nat.add_assoc,drive_step]
    simpa [move,keep_top] using ih (.parked x :: r)

theorem record (p : M.State) (σ : M.Key) (t : ℕ) (l r : List M.Cell) (o : List B) :
    drive M N (t+2*l.length+2) (.store p σ) (l.map .work ++ buf M N o) (r.map .work) =
    drive M N t (.first p) (l.map .work ++ buf M N (o ++ M.emit σ)) (r.map .work) := by
  have e : t+2*l.length+2 = t+1+l.reverse.length+1+l.length := by
    rw [List.length_reverse]
    omega
  rw [e,buf,park,restore]
  simp [buf]

end TensorFrontier.Cubic.Hardness.Machine
