import TensorFrontier.ParityGate
import TensorFrontier.Amplifier

/-!
# Using a bipartite wheel amplifier for a Boolean variable

A wheel has 2d contacts and 2ℓd checkers, with d = 4r. We prove
existence for ℓ = 12. We also keep the separate, conditional
calculation for the smaller wheel with six checkers per contact
of Berman and Karpinski, *On Some Tighter Inapproximability
Results*, Definition 2 and Remark 1.
The amplifier property is that every vertex cut has at least as
many crossing edges as contacts on the smaller contact side.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

abbrev Slots (r : ℕ) := Fin r × Four
abbrev Contacts (r : ℕ) := Slots r × Bool
abbrev Checkers (r ℓ : ℕ) := Contacts r × Fin ℓ
abbrev WheelPoint (r ℓ : ℕ) := Contacts r ⊕ Checkers r ℓ

structure Wheel (r ℓ : ℕ) where
  frame : Piece (Contacts r) (Checkers r ℓ)
  side : WheelPoint r ℓ → Bool
  end_label : ∀ p, side (.inl p) = !p.2
  rim_flip : ∀ v, side (frame.rim v) = !side v
  match_flip : ∀ i, side (.inr (frame.extra i)) = !side (.inr i)
  expand : ∀ c, ∃ a : Bool, (∑ p, bit (c (.inl p)) a) ≤ frame.score c

def WheelExistence (ℓ : ℕ) := ∃ R : ℕ, ∀ r ≥ R, Nonempty (Wheel r ℓ)

theorem twelve : WheelExistence 12 := by
  refine ⟨25,?_⟩
  intro r hr
  have h : 100 ≤ Fintype.card (Slots r) := by
    simp only [Slots,Four,Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨A,hrim,hmatch,hexpand⟩ := Amp.amplifier (Slots r) h
  exact ⟨⟨A,Amp.side,by rintro ⟨x,b⟩; rfl,hrim,hmatch,hexpand⟩⟩

def wheelCost (ℓ : ℕ) : ℝ := 8 + 12*ℓ
def baseScore (ℓ : ℕ) : ℝ := 66 + 12*ℓ
def order (ℓ : ℕ) : ℕ := 48 + 8*ℓ

namespace Wheel
variable {r ℓ : ℕ} (W : Wheel r ℓ)

def pureCut (a : Bool) (v : WheelPoint r ℓ) := phase a (W.side v)

theorem pin_value (a : Bool) (p : Contacts r) :
    W.pureCut a (.inl p) = send a p.2 := by rw [pureCut,W.end_label,send]

def adjust (c : WheelPoint r ℓ → Bool) (v : WheelPoint r ℓ) := phase (c v) (W.side v)

theorem complement (c : WheelPoint r ℓ → Bool) :
    W.frame.score c + W.frame.score (W.adjust c) = wheelCost ℓ * r := by
  have rim : ∀ v, bit (W.adjust c v) (W.adjust c (W.frame.rim v)) =
      1 - bit (c v) (c (W.frame.rim v)) := by
    intro v; rw [adjust,adjust,W.rim_flip,opposite_bit]
  have pair : ∀ i, bit (W.adjust c (.inr i)) (W.adjust c (.inr (W.frame.extra i))) =
      1 - bit (c (.inr i)) (c (.inr (W.frame.extra i))) := by
    intro i; rw [adjust,adjust,W.match_flip,opposite_bit]
  simp only [Piece.score,rim,pair,sum_sub_distrib]
  simp [Contacts,Checkers,Slots,Four,wheelCost]
  ring

theorem pure_price (a : Bool) : W.frame.score (W.pureCut a) = wheelCost ℓ * r := by
  have h := W.complement (fun _ => a)
  have hz : W.frame.score (fun _ => a) = 0 := by simp [Piece.score,bit]
  rw [hz,zero_add] at h
  exact h

theorem rounding (c : WheelPoint r ℓ → Bool) :
    ∃ a, W.frame.score c + (∑ p, bit (c (.inl p)) (send a p.2)) ≤ wheelCost ℓ * r := by
  obtain ⟨a,h⟩ := W.expand (W.adjust c)
  refine ⟨a,?_⟩
  have e (p : Contacts r) : bit (W.adjust c (.inl p)) a =
      bit (c (.inl p)) (send a p.2) := by
    rw [adjust,W.end_label,send,← phase_bit _ a (!p.2),phase_twice]
  simp only [e] at h
  exact (add_le_add_right h _).trans_eq (W.complement c)

end Wheel

end TensorFrontier.Cubic.Parity
