import TensorFrontier.Positions
import Mathlib.Data.ZMod.Basic

/-! # Fitting the tags into the source variables -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Net

variable (S : Net) {p q B n a b d : ℕ}


def overhead := (Fintype.card S.V + 2*Fintype.card S.E) * 2^Fintype.card S.Key + 1

theorem overhead_pos : 0 < overhead S := Nat.succ_pos _

def palette (p o B m : ℕ) : Kit where
  S := S
  A := Fin p → ZMod 2
  xor f := by
    ext i
    change f i + f i = 0
    rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]
  ordinary := o
  serial := 2*B/(2^p)+1
  extra := m

@[simp] theorem palette_card (p o B m : ℕ) : (palette S p o B m).q = 2^p := by
  change Fintype.card (Fin p → ZMod 2) = _
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem serial_room (p o B m : ℕ) : 2*B ≤ (palette S p o B m).q * (palette S p o B m).serial := by
  rw [palette_card]
  exact (Nat.lt_mul_div_succ (2*B) (by positivity : 0 < 2^p)).le

theorem serial_upper (q B : ℕ) : q*(2*B/q+1) ≤ 2*(q^3+B) := by
  rw [mul_add,mul_one]
  have := Nat.mul_div_le (2*B) q
  have := Nat.le_self_pow (by decide : 3 ≠ 0) q
  omega

theorem slots_le (p o B m : ℕ) :
    (palette S p o B m).slotsUsed ≤ (o + overhead S*((2^p)^3+B))*m := by
  rw [Kit.slotsUsed,palette_card]
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  let v := Fintype.card S.V
  let e := Fintype.card S.E
  let f := 2^Fintype.card S.Key
  let q := 2^p
  change (v*q^3 + e*(q*(2*B/q+1))) * f ≤ ((v+2*e)*f+1)*(q^3+B)
  calc
    _ ≤ (v*(q^3+B) + e*(2*(q^3+B))) * f :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
        (Nat.mul_le_mul_left _ (serial_upper q B)))
    _ = (v+2*e)*f*(q^3+B) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- A generous uniform allowance for short subdivisions. -/
def copiesNeeded (a : ℕ) := 2*a*overhead S

theorem copies_pos (ha : 0 < a) : 0 < copiesNeeded S a :=
  Nat.mul_pos (by omega) (overhead_pos _)

theorem price_le (h : copiesNeeded S a * B ≤ b)
    (k : copiesNeeded S a * q^3 ≤ b) : a*(overhead S*(q^3+B)) ≤ b := by
  unfold copiesNeeded at *
  nlinarith

theorem price_small (large : copiesNeeded S a ≤ q) :
    copiesNeeded S a * q^3 ≤ q^5 := by
  have le : copiesNeeded S a ≤ q^2 := large.trans (Nat.le_self_pow (by decide) q)
  exact (Nat.mul_le_mul_right (q^3) le).trans_eq (pow_add q 2 3).symm

end TensorFrontier.Hom
