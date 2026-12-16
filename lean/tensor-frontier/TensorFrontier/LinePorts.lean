import TensorFrontier.Inflation
import TensorFrontier.RisingGraph

/-!
# Reindexing the 63 ports of a vertex replacement

There are three external ports and 30 internal lines with two
ends each. The Boolean records the bipartition of the internal graph.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

open Node

abbrev Line := Fin 3 × Bool × Fin 5
abbrev Mark := Fin 3 ⊕ Line × Bool

def front : Line → Port Node
  | (i,j,0) => (terminal i,branch j)
  | (i,j,1) => (apex j,i)
  | (i,j,2) => (middle i j,0)
  | (i,j,3) => (middle i j,1)
  | (i,j,4) => (middle i j,2)

def rear : Line → Port Node
  | (i,j,0) => (row i j,0)
  | (i,j,1) => (row i j,1)
  | (i,j,2) => (row i j,2)
  | (i,j,3) => (side j false,i)
  | (i,j,4) => (side j true,i)

def key : Mark → Port Node
  | .inl i => (terminal i,0)
  | .inr (l,true) => front l
  | .inr (l,false) => rear l

def index : Port Node → Mark
  | (terminal i,0) => .inl i
  | (terminal i,1) => .inr ((i,false,0),true)
  | (terminal i,2) => .inr ((i,true,0),true)
  | (apex j,i) => .inr ((i,j,1),true)
  | (row i j,0) => .inr ((i,j,0),false)
  | (row i j,1) => .inr ((i,j,1),false)
  | (row i j,2) => .inr ((i,j,2),false)
  | (middle i j,0) => .inr ((i,j,2),true)
  | (middle i j,1) => .inr ((i,j,3),true)
  | (middle i j,2) => .inr ((i,j,4),true)
  | (side j false,i) => .inr ((i,j,3),false)
  | (side j true,i) => .inr ((i,j,4),false)

def entry : Mark ≃ Port Node where
  toFun := key
  invFun := index
  left_inv m := by
    rcases m with i|⟨⟨i,j,k⟩,b⟩
    · rfl
    · cases b <;> cases j <;> fin_cases k <;> rfl
  right_inv p := by
    obtain ⟨z,i⟩ := p
    cases z with
    | terminal | row | middle => fin_cases i <;> rfl
    | apex _ => rfl
    | side j b => cases b <;> rfl

@[simp] theorem shores (l : Line) (b : Bool) :
    (entry (.inr (l,b))).1.shore = b := by
  obtain ⟨i,j,k⟩ := l
  cases b <;> fin_cases k <;> rfl

abbrev Block (X : Type) := Node ⊕ (Line × Site X)
abbrev Vertex (V X : Type) := V × Block X

theorem card_line : Fintype.card Line = 30 := by
  simp [Line]

theorem card_block [Fintype X] :
    Fintype.card (Block X) = 21 + 60 * Fintype.card X := by
  simp only [Block, Site, Fintype.card_sum, Fintype.card_prod, Node.card, Fintype.card_fin,
    Fintype.card_bool]
  ring

theorem card_vertex [Fintype X] [Fintype V] : Fintype.card (Vertex V X) =
    Fintype.card V * (21 + 60 * Fintype.card X) := by
  rw [Fintype.card_prod,card_block]

def old (v : V) (x : Node) : Vertex V X := (v,.inl x)

def inner (v : V) (l : Line) (z : Site X) : Vertex V X := (v,.inr (l,z))

def port (v : V) (m : Mark) : Port (Vertex V X) :=
  (old v (entry m).1,(entry m).2)

end Girth

end TensorFrontier.Cubic
