import TensorFrontier.WheelCut

/-!
# Joining many parity tests to the variable wheels

A regular instance has r equations per variable on average. Its
incidence bijection gives every variable exactly 4r occurrences.
Positions need not be distinct variables within an equation.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

abbrev Form (X : Type) (r : ℕ) := (X × Fin r) × Four ≃ X × Slots r
abbrev Point (X : Type) (r ℓ : ℕ) :=
  Piece.Sites (X × Fin r) Inlet Cross X (Contacts r) (Checkers r ℓ)

namespace Form
variable {X : Type} {r ℓ : ℕ} (P : Form X r) (W : Wheel r ℓ)

def contacts : (X × Fin r) × Inlet ≃ X × Contacts r where
  toFun := fun (q,i,b) => ((P (q,i)).1, (P (q,i)).2,b)
  invFun := fun (x,k,b) => ((P.symm (x,k)).1, (P.symm (x,k)).2,b)
  left_inv := by rintro ⟨q,i,b⟩; simp
  right_inv := by rintro ⟨x,k,b⟩; simp

def graph : Network (Point X r ℓ) := (Piece.sewn gate W.frame P.contacts).graph

def input (a : X → Bool) (q : X × Fin r) : Bits := fun i => a (P (q,i)).1

variable [Fintype X]

def satisfied (a : X → Bool) := ∑ q, flag (odd (P.input a q))

def count (X : Type) [Fintype X] (r : ℕ) : ℝ := Fintype.card X * (r : ℝ)

theorem card_points : Fintype.card (Point X r ℓ) = order ℓ * Fintype.card X * r := by
  simp [Point,Piece.Sites,Inlet,Cross,Four,Slots,Contacts,Checkers,order]
  ring

variable (u : X × Fin r → Inlet ⊕ Cross → Bool)
  (l : X → WheelPoint r ℓ → Bool) (a : X → Bool)

def uniform (i : X) := W.pureCut (a i)

theorem wire_sum :
    (∑ q, wire (u q) (P.input a q)) =
      ∑ t, bit (Piece.pins u t) (Piece.pins (uniform W a) (P.contacts t)) := by
  rw [Fintype.sum_prod_type (α₁ := X × Fin r) (α₂ := Inlet)]
  simp [wire, Piece.pins,uniform,contacts,Wheel.pin_value,input]

theorem price :
    (P.graph W).value (Piece.paint u (uniform W a)) =
      (∑ q, (gate.score (u q) + wire (u q) (P.input a q))) + wheelCost ℓ * count X r := by
  rw [graph,Piece.price,sum_add_distrib,P.wire_sum W u a]
  simp [uniform,Wheel.pure_price,count]
  ring

theorem round :
    ∃ a, (P.graph W).value (Piece.paint u l) ≤
      (P.graph W).value (Piece.paint u (uniform W a)) := by
  choose a ha using fun i => W.rounding (l i)
  refine ⟨a,?_⟩
  have core := sum_le_sum (s := univ) (fun i _ => ha i)
  rw [sum_add_distrib] at core
  have bound := sum_le_sum (s := univ) (fun t _ =>
    bit_path (Piece.pins u t) (Piece.pins (uniform W a) (P.contacts t))
      (Piece.pins l (P.contacts t)))
  rw [sum_add_distrib] at bound
  have transport := Equiv.sum_comp P.contacts
    (fun z => bit (Piece.pins (uniform W a) z) (Piece.pins l z))
  rw [Fintype.sum_prod_type (α₁ := X) (α₂ := Contacts r)] at transport
  have move : (∑ t, bit (Piece.pins (uniform W a) (P.contacts t)) (Piece.pins l (P.contacts t))) =
      ∑ i, ∑ p, bit (l i (.inl p)) (send (a i) p.2) := by
    refine transport.trans ?_
    simp only [Piece.pins,uniform,Wheel.pin_value]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun p _ => swap_bit _ _))
  rw [move] at bound
  rw [graph,Piece.price,Piece.price]
  have pure : (∑ i, W.frame.score (uniform W a i)) = ∑ _i : X, wheelCost ℓ * (r:ℝ) :=
    sum_congr rfl (fun i _ => W.pure_price (a i))
  rw [pure]
  linarith only [core,bound]

end Form

end TensorFrontier.Cubic.Parity
