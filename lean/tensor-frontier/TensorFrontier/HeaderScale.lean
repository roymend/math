import TensorFrontier.MatrixWords
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Multiplication by a constant on least-significant-bit first words

Positive integers store their predecessor. The initial carry for
multiplication by a+1 is therefore a. The remaining carry after
the last bit is written with the ordinary, unsigned binary code.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Tabulate

def bits (n : ℕ) : Binary := (Nat.digits 2 n).map (fun b => decide (b = 1))

def read (v : Binary) := Nat.ofDigits 2 (v.map Bool.toNat)

theorem read_bits (n : ℕ) : read (bits n) = n := by
  rw [read,bits,List.map_map]
  have eq : (Nat.digits 2 n).map (Bool.toNat ∘ (fun b => decide (b = 1))) =
      Nat.digits 2 n := by
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    apply List.map_congr_left
    intro b hb
    have h := Nat.digits_lt_base (by decide : 1 < (2:ℕ)) hb
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> decide
  rw [eq,Nat.ofDigits_digits]

variable {a : ℕ}

def part (q : Fin (a+1)) (b : Bool) : ℕ :=
  q.val + (a+1)*b.toNat

def carry (q : Fin (a+1)) (b : Bool) : Fin (a+1) :=
  ⟨part q b / 2, by cases b <;> simp [part] <;> omega⟩

def digit (q : Fin (a+1)) (b : Bool) := decide (part q b % 2 = 1)

def write : Fin (a+1) → Binary → Binary
  | q, [] => bits q.val
  | q, b :: bs => digit q b :: write (carry q b) bs

theorem read_write (q : Fin (a+1)) (s : Binary) :
    read (write q s) = q.val + (a+1) * read s := by
  induction s generalizing q with
  | nil => simp [write,read_bits,show read [] = 0 by rfl]
  | cons b bs ih =>
    have e : (digit q b).toNat + 2 * (carry q b).val = part q b := by
      simp only [digit,carry]
      by_cases h : part q b % 2 = 1 <;> simp [h] <;> omega
    rw [write]
    change (digit q b).toNat + 2 * read (write (carry q b) bs) =
      q.val + (a+1)*(b.toNat + 2*read bs)
    rw [ih,Nat.mul_add,Nat.mul_add (a+1), ← Nat.add_assoc,e,part]
    rw [Nat.add_assoc, Nat.mul_left_comm 2]

theorem product (a : ℕ) (s : Binary) :
    numeral (write (Fin.last a) s) = (a+1)*numeral s := by
  change read _ + 1 = (a+1)*(read s+1)
  rw [read_write,Nat.mul_succ,Fin.val_last]
  omega

end TensorFrontier.Cubic.Hardness.Tabulate
