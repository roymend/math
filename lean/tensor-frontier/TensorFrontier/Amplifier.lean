import TensorFrontier.BipartiteWheel

/-!
# Existence of a bipartite amplifier with two contacts per slot

The two contact labels of each slot are opposite. Every cut has
at least as many crossing edges as contacts of the minority color.
There are twelve checkers per contact, with one matching edge each.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

variable {X : Type} [Fintype X]

theorem cost {p : Perm X} {o : X} (h : connected p o)
    (π : Perm (Shore X)) (a : RingPoint (Row X) → Bool) :
    ((rim h).fee π a : ℝ) = (piece p π).score a := by
  rw [Rim.fee,Nat.cast_add,border_value,mismatch_value]
  rfl

theorem minority {p : Perm X} {o : X} (h : connected p o) (π : Perm (Shore X))
    (a : RingPoint (Row X) → Bool)
    (bound : ones (fun i => a (.inl i)) ≤ (rim h).fee π a ∨
      ones (fun i => !a (.inl i)) ≤ (rim h).fee π a) :
    ∃ b, (∑ i, bit (a (.inl i)) b) ≤ (piece p π).score a := by
  rw [← cost h]
  rcases bound with l|r
  · refine ⟨false, le_trans (b := (ones (fun i => a (.inl i)) : ℝ)) ?_ (by exact_mod_cast l)⟩
    rw [ones,Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    cases a (.inl i) <;> norm_num [bit]
  · refine ⟨true, le_trans (b := (ones (fun i => !a (.inl i)) : ℝ)) ?_ (by exact_mod_cast r)⟩
    rw [ones,Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    cases a (.inl i) <;> norm_num [bit]

theorem amplifier (X : Type) [Fintype X] (hx : 100 ≤ Fintype.card X) :
    ∃ A : Piece (Row X) (Inner (Row X)),
      (∀ v, side (A.rim v) = !side v) ∧
      (∀ i, side (.inr (A.extra i)) = !side (.inr i)) ∧
      ∀ a, ∃ b, (∑ c, bit (a (.inl c)) b) ≤ A.score a := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p,o,h⟩ := cyclic X
  have hc : Fintype.card (Row X) = 2 * Fintype.card X := by simp [Row,mul_comm]
  have hu : Fintype.card (Shore X) = 12 * Fintype.card X := by simp [Shore,Dozen,mul_comm]
  obtain ⟨π,hπ⟩ := (rim h).matching hx hc hu (interval h)
  exact ⟨piece p π,opposite p,other_label π,fun c => minority h π c (hπ c)⟩

end TensorFrontier.Cubic.Parity.Amp
