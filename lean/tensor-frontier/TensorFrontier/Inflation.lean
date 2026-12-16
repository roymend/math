import TensorFrontier.CubicNetwork

/-!
# The 21-vertex replacement

This part is executable. The function `rewire` answers one query to
the output matching using at most one query to the input matching.
The two branches use the Boolean index, with one shared triple of
terminals. Each branch has nine new vertices.
-/
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}

inductive Node
  | terminal (i : Fin 3)
  | row (i : Fin 3) (j : Bool)
  | middle (i : Fin 3) (j : Bool)
  | apex (j : Bool)
  | side (j k : Bool)
  deriving DecidableEq, Repr

namespace Node

abbrev Positions := Fin 3 ⊕ Bool × (Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ Bool)

def code : Positions ≃ Node where
  toFun
    | .inl i => terminal i
    | .inr (j,.inl i) => row i j
    | .inr (j,.inr (.inl i)) => middle i j
    | .inr (j,.inr (.inr (.inl _))) => apex j
    | .inr (j,.inr (.inr (.inr k))) => side j k
  invFun
    | terminal i => .inl i
    | row i j => .inr (j,.inl i)
    | middle i j => .inr (j,.inr (.inl i))
    | apex j => .inr (j,.inr (.inr (.inl ())))
    | side j k => .inr (j,.inr (.inr (.inr k)))
  left_inv := by rintro (i|⟨j,i|i|_|k⟩) <;> rfl
  right_inv := by intro x;cases x <;> rfl

instance : Fintype Node := Fintype.ofEquiv Positions code

@[simp] theorem card : Fintype.card Node = 21 := by
  rw [← Fintype.card_congr code]
  simp [Positions]

theorem sum (f : Node → ℝ) :
    ∑ z, f z = (∑ i, f (terminal i)) + ∑ j, ((∑ i, f (row i j)) +
      ((∑ i, f (middle i j)) + (f (apex j) + ∑ k, f (side j k)))) := by
  rw [← code.sum_comp]
  simp only [Positions,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique]
  rfl

def shore : Node → Bool
  | terminal _ | apex _ | middle _ _ => true
  | row _ _ | side _ _ => false

def branch (j : Bool) : Fin 3 := if j then 2 else 1

end Node

open Node

def rewire (A : Port V → Port V) : Port (V × Node) → Port (V × Node)
  | ((v,terminal i),0) => let t := A (v,i); ((t.1,terminal t.2),0)
  | ((v,terminal i),1) => ((v,row i false),0)
  | ((v,terminal i),2) => ((v,row i true),0)
  | ((v,row i j),0) => ((v,terminal i),branch j)
  | ((v,row i j),1) => ((v,apex j),i)
  | ((v,row i j),2) => ((v,middle i j),0)
  | ((v,middle i j),0) => ((v,row i j),2)
  | ((v,middle i j),1) => ((v,side j false),i)
  | ((v,middle i j),2) => ((v,side j true),i)
  | ((v,apex j),i) => ((v,row i j),1)
  | ((v,side j k),i) => ((v,middle i j),branch k)

namespace Network
variable (G : Network V)

def inflate : Network (V × Node) where
  mate := rewire G.mate
  back := by
    rintro ⟨⟨v,n⟩,p⟩
    cases n with
    | terminal i =>
      fin_cases p
      · have e := G.back (v,i)
        change (( (G.mate (G.mate (v,i))).1, terminal (G.mate (G.mate (v,i))).2),0) =
          ((v,terminal i),0)
        rw [e]
      · rfl
      · rfl
    | row i j => cases j <;> fin_cases p <;> rfl
    | middle i j => fin_cases p <;> rfl
    | apex j => rfl
    | side j k => cases k <;> rfl
  other := by
    rintro ⟨⟨v,n⟩,p⟩
    cases n with
    | terminal i =>
      fin_cases p
      · exact fun eq => G.other (v,i) (congrArg (@Prod.fst V Node) eq)
      · simp [rewire]
      · simp [rewire]
    | row i j => fin_cases p <;> simp [rewire]
    | middle i j => fin_cases p <;> simp [rewire]
    | apex j => simp [rewire]
    | side j k => simp [rewire]

theorem simple : G.inflate.Simple := by
  rintro ⟨v,n⟩ i j e
  cases n <;> fin_cases i <;> fin_cases j <;> first | rfl | simp [dst,inflate,rewire] at e

theorem order [Fintype V] : Fintype.card (V × Node) = 21*Fintype.card V := by
  simp [mul_comm]

end Network

end TensorFrontier.Cubic
