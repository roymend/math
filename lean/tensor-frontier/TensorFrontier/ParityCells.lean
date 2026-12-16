import TensorFrontier.ParityIndex

/-!
# One-letter access to the incidence matrix

A same-kind cell records the two local coordinates and whether
the two indices name the same equation or the same variable. A
mixed cell records the local coordinates and the incidence bits
between these indices. This data is independent of the wheel.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

open Hardness
variable {X C I : Type} {r ℓ : ℕ}

abbrev Signal (r : ℕ) := Inlet → Contacts r → Bool
abbrev Cell (r ℓ : ℕ) :=
  (GatePoint × GatePoint × Bool) ⊕ (WheelPoint r ℓ × WheelPoint r ℓ × Bool) ⊕
    (GatePoint × WheelPoint r ℓ × Bool × Signal r)

namespace Form
variable (P : Form X r) (W : Wheel r ℓ)

def signals (q : X × Fin r) (x : X) : Signal r := fun i p =>
  decide (P.contacts (q,i) = (x,p))

theorem query (q : X × Fin r) (x : X) (i : Inlet) (p : Contacts r) :
    P.signals q x i p = true ↔ P (q,i.1) = (x,p.1) ∧ i.2 = p.2 := by
  simp [signals,contacts,Prod.ext_iff,and_assoc]

def cell : Point X r ℓ → Point X r ℓ → Cell r ℓ
  | .inl (q,a), .inl (s,b) => .inl (a,b,decide (q = s))
  | .inr (x,a), .inr (y,b) => .inr (.inl (a,b,decide (x = y)))
  | .inl (q,a), .inr (x,b) => .inr (.inr (a,b,false,P.signals q x))
  | .inr (x,b), .inl (q,a) => .inr (.inr (a,b,true,P.signals q x))

def internalEdge (A : Piece C I) (a b : C ⊕ I) (same : Bool) : Relation (Fin 3)
  | 0,j => decide (same = true ∧ A.rim a = b ∧ 1 = j)
  | 1,j => decide (same = true ∧ A.rim.symm a = b ∧ 0 = j)
  | 2,j => match a,b with
    | .inr u, .inr v => decide (same = true ∧ A.extra u = v ∧ 2 = j)
    | _,_ => false

def pairBit (s : Signal r) : GatePoint → WheelPoint r ℓ → Bool
  | .inl i, .inl p => s i p
  | _,_ => false

def decode : Cell r ℓ → Relation (Fin 3)
  | .inl (a,b,t) => internalEdge gate a b t
  | .inr (.inl (a,b,t)) => internalEdge W.frame a b t
  | .inr (.inr (a,b,_,s)) => fun i j =>
      decide (i = 2 ∧ j = 2 ∧ pairBit s a b = true)

theorem lookup (u v : Point X r ℓ) (i j : Fin 3) :
    decode W (P.cell u v) i j = decide ((P.graph W).mate (u,i) = (v,j)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  rcases u with ⟨q,a⟩|⟨x,a⟩ <;> rcases v with ⟨s,b⟩|⟨y,b⟩ <;>
    fin_cases i <;>
    simp [decode,cell,graph,Piece.sewn,Band.graph,Band.link,internalEdge,and_assoc] <;>
    cases a <;> cases b <;> simp [Piece.bridge,pairBit,signals,and_assoc]
  · rw [and_comm,Prod.ext_iff,and_assoc,eq_comm (a := j)]
  · rw [and_comm,eq_comm (b := (_, _)),← Equiv.symm_apply_eq,Prod.ext_iff,and_assoc,eq_comm (a := j)]

end Form

end TensorFrontier.Cubic.Parity
