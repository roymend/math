import TensorFrontier.ViewMarks

/-!
# Recovering variable equality and ranks in the long-code test
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {D n : ℕ} {X Y : Type}

def reverseInfo : Bounded.Mark D → Bounded.Mark D
  | none => none
  | some ⟨d,i,j⟩ => some ⟨d,j,i⟩

theorem Endpoints.back (S : Endpoints D n) (a b) :
    reverseInfo (S.pairInfo a b) = S.pairInfo b a := by
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  by_cases e : y = x
  · subst y; simp [pairInfo,reverseInfo]
  · simp [pairInfo,reverseInfo,e,Ne.symm e]

def reverse (v : View D X Y) : View D X Y :=
  (v.1,v.2.2.1,v.2.1,reverseInfo v.2.2.2.1,reverseInfo v.2.2.2.2)

namespace Game
variable (G : Game D n X Y)

theorem back (e f : Fin n) : reverse (G.view e f) = G.view f e := by
  simp only [reverse,view,Endpoints.back,eq_comm]

variable [Fintype X] [Fintype Y]

theorem lift (e f : Fin n) (z w : Query X Y) :
    G.equations.mark (G.assemble (e,z)) (G.assemble (f,w)) =
      liftView (G.view e f) z w := by
  rcases z with z|z <;> rcases w with w|w
  · exact G.leftInfo (G.dst.slots e) (G.dst.slots f) z w
  · change G.equations.mark (G.leftEntry (G.dst.slots e) z)
      (G.rightEntry (G.src.slots f) w) = none
    simp [equations,Variables,Bounded.mark,leftEntry,rightEntry]
  · change G.equations.mark (G.rightEntry (G.src.slots e) z)
      (G.leftEntry (G.dst.slots f) w) = none
    simp [equations,Variables,Bounded.mark,leftEntry,rightEntry]
  · exact G.rightInfo (G.src.slots e) (G.src.slots f) z w

theorem read_mark (e f : Fin n) (x y : Coins X Y) (i j : Four) :
    G.equations.mark (G.equations.pos ((unfoldIndex n X Y).symm (e,x),i))
      (G.equations.pos ((unfoldIndex n X Y).symm (f,y),j)) =
      compareQueries (G.view e f) x y i j := by
  rw [G.at_position,G.at_position]
  exact G.lift _ _ _ _

end Game

end TensorFrontier.Cubic.Parity.Projection
