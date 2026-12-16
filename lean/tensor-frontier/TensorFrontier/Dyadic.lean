import Mathlib.Data.Nat.Log
import OAI.Computability.VPVNP.PolynomialBounds

/-!
# Passing between the host order and the witness alphabet

The exponent relating the two is fixed before choosing the witness.
Arbitrary constants depending on the witness only raise the threshold.
-/
noncomputable section
open Finset OAI OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom

variable {H L J M n p q h t : ℕ}


def Short (h L n : ℕ) := ∃ t : ℕ, h ≤ 2^t ∧ t^(2*L) ≤ n^(L-1)

theorem dyadic (J M : ℕ) (j : 0 < J) :
    ∃ N, ∀ n ≥ N, ∃ p : ℕ, M ≤ 2^p ∧ (2^p)^J ≤ n ∧ n ≤ (2^p)^(J+1) := by
  let K := max J M
  refine ⟨2^(K*J),fun n hn => ?_⟩
  let x := Nat.log 2 n
  let p := x/J
  have pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have low : K*J ≤ x := by
    by_contra! bad
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).not_ge (a.trans hn)
  have kp : K ≤ p := (Nat.le_div_iff_mul_le j).mpr low
  refine ⟨p, (le_max_right ..).trans (kp.trans Nat.lt_two_pow_self.le), ?_, ?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self x J)).trans
      (Nat.pow_log_le_self 2 pos.ne')
  · rw [← pow_mul]
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    apply Nat.pow_le_pow_right (by decide)
    have e : x < J*(p+1) := Nat.lt_mul_div_succ x j
    have le : J ≤ p := (le_max_left ..).trans kp
    rw [mul_add,mul_one,mul_comm J] at e
    rw [mul_add,mul_one]
    omega

theorem Short.scaled (short : Short h L n) (hl : 1 ≤ L)
    (hq : 1 ≤ q) (hn : n ≤ q^(2*(16*L)+8+1)) :
    h ≤ 2^(q^(16*L-1)) := by
  obtain ⟨t,hh,ht⟩ := short
  apply hh.trans
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.pow_le_pow_iff_left (by omega : 2*L ≠ 0)).mp
  apply (ht.trans (Nat.pow_le_pow_left hn _)).trans
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right hq
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [show 16*(l+1)-1 = 16*l+15 by omega, show l.succ - 1 = l by omega]
  nlinarith

theorem absorb {f : ℕ → ℕ} (h : PolynomiallyBounded f) :
    ∃ b N : ℕ, ∀ n ≥ N, f n ≤ n^b := by
  obtain ⟨A,b,N,h⟩ := h
  exact ⟨b+1,max N A,fun n hn => (h n (by omega)).trans
    ((Nat.mul_le_mul_right _ (by omega : A ≤ n)).trans_eq (pow_succ' n b).symm)⟩

end TensorFrontier.Hom
