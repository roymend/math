import TensorFrontier.ParityLayout

/-!
# Four bits tested by an ordinary cut

After alternating around the cycles, the matching edges implement
the four sign patterns 0000, 1100, 1010, 0110. An odd input gives
twelve cut edges at optimum. An even input gives ten.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

abbrev Bits := Four → Bool

def odd (x : Bits) := xor (xor (x 0) (x 1)) (xor (x 2) (x 3))

def hits (x y : Bits) : ℕ :=
  ∑ i : Four, ∑ j : Four, mis (phase (x i) (sign (row i j))) (phase (y j) (sign (col j i)))

def quota (x : Bits) : ℕ := if odd x then 12 else 10

set_option maxHeartbeats 1600000 in
private theorem value_table :
    ∀ a b c d : Bool,
      (∀ e f g h : Bool, hits (vec a b c d) (vec e f g h) ≤ quota (vec a b c d)) ∧
      (∃ e f g h : Bool, hits (vec a b c d) (vec e f g h) = quota (vec a b c d)) := by
  decide +kernel

theorem value (x : Bits) :
    (∀ y : Bits, hits x y ≤ quota x) ∧ ∃ y : Bits, hits x y = quota x := by
  have expand (y : Bits) : vec (y 0) (y 1) (y 2) (y 3) = y := by
    funext i; fin_cases i <;> rfl
  have h := value_table (x 0) (x 1) (x 2) (x 3)
  rw [expand] at h
  constructor
  · intro y
    simpa only [expand] using h.1 (y 0) (y 1) (y 2) (y 3)
  obtain ⟨e,f,g,b,hb⟩ := h.2
  exact ⟨vec e f g b,hb⟩

def reward (x : Bits) : ℝ := 10 + 2 * flag (odd x)

theorem quota_eq (x : Bits) : (quota x : ℝ) = reward x := by
  unfold quota reward flag
  cases odd x <;> norm_num

theorem changed (z x : Bits) :
    reward z ≤ reward x + ∑ i, 2 * bit (z i) (x i) := by
  by_cases e : z = x
  · simp [e, bit]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  have h : 2 * bit (z i) (x i) ≤ ∑ j, 2 * bit (z j) (x j) :=
    single_le_sum (f := fun j => 2 * bit (z j) (x j))
      (by intro j _; unfold bit; split <;> norm_num) (mem_univ i)
  rw [show bit (z i) (x i) = 1 by simp [bit,hi]] at h
  unfold reward flag
  cases odd z <;> cases odd x <;> simp <;> linarith

end TensorFrontier.Cubic.Parity
