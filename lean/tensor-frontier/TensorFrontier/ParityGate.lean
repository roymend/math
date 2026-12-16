import TensorFrontier.ParityPiece

/-!
# The eight-terminal cut function

With the two opposite terminals of each hexagon connected to replicas
of the same signed input, an optimal cut scores 58 plus twice the truth
value of the odd-parity predicate.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

theorem spin6 (v : Rows) (w : Cols) (i : Four) (b : Bool) :
    (∑ k : Six, bit (color v w (.inl (i,k))) (color v w (around (.inl (i,k))))) +
       ((1 - bit (v i 0) b) + (1 - bit (v i 3) b)) = hexagon (v i) b := by
  have h : ∀ k : Six, sign (k+1) = !sign k := by decide +kernel
  simp only [next_row,color,h,opposite_bit]
  rw [show ∀ f : Six → ℝ, (∑ k, f k) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) by
    intro f; simp only [Six,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]; rfl]
  unfold hexagon
  norm_num [Six]
  ring

theorem spin4 (v : Rows) (w : Cols) (j : Four) :
    (∑ k : Four, bit (color v w (.inr (j,k))) (color v w (around (.inr (j,k))))) =
      square (w j) := by
  have h : ∀ k : Four, sign (k+1) = !sign k := by decide +kernel
  simp only [next_col,color,h,opposite_bit,Fin.sum_univ_four,square]
  norm_num [Four]
  ring

theorem internal (v : Rows) (w : Cols) :
    (∑ t, bit (play v w (.inr t)) (play v w (.inr (gate.extra t))))/2 =
      ∑ i, ∑ j, test v w i j := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool,← div_eq_mul_inv]
  change (bit (phase (w j (col j i)) _) (phase (v i (row i j)) _) +
      test v w i j)/2 = _
  rw [swap_bit]
  change (test v w i j + test v w i j)/2 = _
  ring

theorem account (v : Rows) (w : Cols) (x : Bits) :
    gate.score (play v w) + wire (play v w) x = tally x v w := by
  rw [Piece.score,internal,wires]
  have h : (∑ t, bit (play v w t) (play v w (gate.rim t))) =
      ∑ k, bit (color v w k) (color v w (around k)) := by
    rw [← Equiv.sum_comp layout (fun k => bit (color v w k) (color v w (around k)))]
    simp only [play,gate,trans_apply,apply_symm_apply]
  rw [h,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have h₆ := sum_congr (s₁ := univ) rfl (fun i _ => spin6 v w i (x i))
  rw [sum_add_distrib] at h₆
  simp only [spin4,tally]
  linarith only [h₆]

theorem test_maximum (x : Bits) :
    (∀ u, gate.score u + wire u x ≤ 58 + 2*flag (odd x)) ∧
    (∃ u, gate.score u + wire u x = 58 + 2*flag (odd x)) := by
  have e : 48 + reward x = 58 + 2*flag (odd x) := by unfold reward; ring
  constructor
  · intro u
    obtain ⟨v,w,rfl⟩ := play_all u
    rw [account]
    exact (upper x v w).trans_eq e
  obtain ⟨y,h⟩ := attain x
  exact ⟨play (monoRow x) (monoCol y),by rw [account,h,e]⟩

end TensorFrontier.Cubic.Parity
