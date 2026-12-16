import TensorFrontier.Capacity
import TensorFrontier.Sparse

/-!
# Choosing the number of colors for the small-side argument

The number of tags is a large power of the alphabet size. We reserve
four additional powers for the schema and its auxiliary labels.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Net

variable (S : Net) {p q B n a b d : ℕ}

variable {H t L h : ℕ}

theorem auxiliary_room (le : 8 ≤ H) (base : 2 ≤ q) :
    Moments.cost (q^H) 0 + (q^5+1) ≤ q^(2*H+4) := by
  let r := q^H
  have hr : 1 ≤ r := Nat.one_le_pow _ _ (by omega)
  have sm : q^5 ≤ r := Nat.pow_le_pow_right (by omega) (by omega)
  have e : q^(2*H+4) = r^2*q^4 := by rw [pow_add,mul_comm 2 H,pow_mul]
  rw [e]
  have big : 16 ≤ q^4 := Nat.pow_le_pow_left base 4
  apply le_trans _ (Nat.mul_le_mul_left (r^2) big)
  change (r+1)*(2*(0+r)+1)+(q^5+1) ≤ _
  nlinarith

theorem auxiliary_size (le : 8 ≤ H) (large : 2*H+8 ≤ q)
    (hh : h ≤ 2^(q^(H-1))) :
    h*(q^(2*H+4))^(q^5) ≤ 2^(q^H) := by
  have base : 2 ≤ q := by omega
  have small : q * ((2*H+4)*q^5) ≤ q^(H-1) := by
    calc
      _ ≤ q*(q*q^5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = q^7 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have sum : q^(H-1) + q*( (2*H+4)*q^5) ≤ q^H := by
    calc
      _ ≤ q^(H-1)*2 := by omega
      _ ≤ q^(H-1)*q := Nat.mul_le_mul_left _ base
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [← pow_mul]
  apply (Nat.mul_le_mul hh
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := q)).le ((2*H+4)*q^5))).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) sum

theorem auxiliary_fit (cost : copiesNeeded S 1 ≤ 2^p) (room : (2^p)^(2*H+8) ≤ n) :
    (palette S p 1 0 ((2^p)^(2*H+4))).slotsUsed ≤ n := by
  apply (slots_le ..).trans
  rw [add_zero]
  apply le_trans _ room
  rw [show 2*H+8 = 4+(2*H+4) by omega,pow_add _ 4 (2*H+4)]
  apply Nat.mul_le_mul_right
  let q := 2^p
  have h : 1+overhead S ≤ q := by
    have := overhead_pos S
    unfold copiesNeeded at cost
    dsimp [q]; omega
  calc
    _ ≤ (1+overhead S)*q^3 := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.one_le_pow _ _ (by unfold q; positivity)) _
    _ ≤ q*q^3 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

end TensorFrontier.Hom
