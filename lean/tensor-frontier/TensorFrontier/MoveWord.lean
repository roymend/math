import TensorFrontier.BufferWord

/-!
# Exact simulation cost of an instruction of the first machine
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Machine

variable {A B C : Type} (M : Machine A B) (N : Machine B C)
    [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem observe (l : List M.Cell) (z : List N.Cell) :
    see M N ((l.map .work ++ z.map .next : List (Tape M N))).head? = l.head? := by
  cases l <;> cases z <;> rfl

omit [Fintype A] [Fintype B] [Fintype C] in
theorem observe_right (r : List M.Cell) :
    see M N (r.map .work).head? = r.head? := by
  cases r <;> rfl

omit [Fintype A] [Fintype B] [Fintype C] in
theorem retain (l : List M.Cell) (z : List N.Cell) :
    let a : List (Tape M N) := l.map .work ++ z.map .next
    keep M N a.head? ++ a.tail = l.tail.map .work ++ z.map .next := by
  cases l <;> cases z <;> rfl

def sim (t : ℕ) (q : M.State) (l r : List M.Cell) (o : List B) :=
  drive M N t (.first q) (l.map .work ++ buf M N o) (r.map .work)

theorem stop (t : ℕ) (q : M.State) (l r : List M.Cell) (o : List B)
    (e : M.transition q l.head? r.head? = none) :
    sim M N (t+o.length+r.length+l.length+4) q l r o = N.eval t o := by
  rw [sim, drive_step]
  simp only [move,buf,observe,observe_right,e,keep_top]
  simpa [buf] using clear M N t l r o

theorem follow (t : ℕ) (q p : M.State) (l r u v : List M.Cell) (o w : List B)
    (e : M.transition q l.head? r.head? = some (p,u,v,w)) :
    sim M N (t+2*(u ++ l.tail).length+3) q l r o =
      sim M N t p (u ++ l.tail) (v ++ r.tail) (o ++ w) := by
  rw [sim,drive_step]
  simp only [move,buf,observe,observe_right,e, List.append_assoc,retain,rest]
  simpa [sim,buf,emit,e] using record M N p (q,l.head?,r.head?) t (u ++ l.tail) (v ++ r.tail) o

end TensorFrontier.Cubic.Hardness.Machine
