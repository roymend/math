import TensorFrontier.LinePorts

/-!
# A cubic replacement with one large bipartite graph per internal line

Delete the origin edge of matching zero. Attach the two free ports
to the opposite shores of the old internal line. The three external
ports at each original vertex are unchanged.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

open Node

variable (G : Network V) (D : Plug X)

def start (v : V) : Mark → Port (Vertex V X)
  | .inl i => port (G.mate (v,i)).1 (.inl (G.mate (v,i)).2)
  | .inr (l,b) => (inner v l (!b,D.origin),0)

def resume (v : V) (l : Line) (z : Site X) (i : Letter) : Port (Vertex V X) :=
  if z.2 = D.origin ∧ i = 0 then port v (.inr (l,!z.1))
  else (inner v l (D.step z i),i)

def splice : Port (Vertex V X) → Port (Vertex V X)
  | ((v,.inl x),i) => start G D v (entry.symm (x,i))
  | ((v,.inr (l,z)),i) => resume D v l z i

theorem splice_port (v : V) (m : Mark) :
    splice G D (port v m) = start G D v m := by
  change start G D v (entry.symm (entry m)) = _
  rw [symm_apply_apply]

theorem splice_inner (v : V) (l : Line) (z : Site X) (i : Letter) :
    splice G D (inner v l z,i) = resume D v l z i := rfl

theorem as_port (v : V) (x : Node) (i : Letter) :
    (old v x,i) = port (X := X) v (entry.symm (x,i)) := by
  simp [port]

theorem back_port (v : V) (m : Mark) :
    splice G D (splice G D (port v m)) = port v m := by
  rw [splice_port]
  rcases m with i|⟨l,b⟩
  · rw [start,splice_port,start]
    simp only [Prod.mk.eta,G.back (v,i)]
  · rw [start,splice_inner]
    simp [resume]

theorem step_zero (z : Site X) : (D.step z 0).2 = z.2 := by
  rcases z with ⟨b,x⟩
  cases b <;> simp [Plug.step,D.zero]

theorem back_inner (v : V) (l : Line) (z : Site X) (i : Letter) :
    splice G D (splice G D (inner v l z,i)) = (inner v l z,i) := by
  rw [splice_inner,resume]
  split
  · rename_i h
    rw [splice_port,start]
    simp only [Bool.not_not,← h.1,h.2,Prod.mk.eta]
  · rename_i h
    have keep : ¬((D.step z i).2 = D.origin ∧ i = 0) := by
      rintro ⟨e,rfl⟩
      exact h ⟨(step_zero D z).symm.trans e,rfl⟩
    rw [splice_inner,resume]
    simp [keep,D.invert]

def replace : Network (Vertex V X) where
  mate := splice G D
  back := by
    rintro ⟨⟨v,x|⟨l,z⟩⟩,i⟩
    · change splice G D (splice G D (old v x,i)) = (old v x,i)
      rw [as_port]
      exact back_port ..
    · exact back_inner ..
  other := by
    rintro ⟨⟨v,x|⟨l,z⟩⟩,i⟩
    · change (start G D v (entry.symm (x,i))).1 ≠ _
      cases entry.symm (x,i) with
      | inl k => exact fun e => G.other (v,k) (congrArg (@Prod.fst V (Block X)) e)
      | inr a => simp [start,inner]
    · change (resume D v l z i).1 ≠ _
      rw [resume]
      split
      · simp [port,old]
      · intro e
        have eq : D.step z i = z := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj e).2)).2
        have := D.cross z i
        rw [eq] at this
        cases z.1 <;> simp_all

end Girth

end TensorFrontier.Cubic
