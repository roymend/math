import TensorFrontier.Roles
import TensorFrontier.Encode

/-!
# Encoding all the port tests with one number

The target is the all-ones vector. A sufficiently large common summand
first bounds the total count by the number of ports. The remaining
digits then recover every port count, with a radix independent of the
input size.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

namespace Net
variable {S : Net} {P : Pattern} {r : P.V → S.Role} {a : S.Act P}


variable (S) in
abbrev slots := Fintype.card S.Port

def digit (S : Net) (p : S.Port) := (S.slots+1) ^ (Fintype.equivFin S.Port p).val

def base (S : Net) := (S.slots+1) * (∑ p, S.digit p) + 1

def weight (S : Net) (p : S.Port) := S.digit p + S.base

def code (S : Net) (m : S.Port → ℕ) := ∑ p, m p * S.weight p

def target (S : Net) := ∑ p, S.weight p

theorem code_eq (m : S.Port → ℕ) :
    S.code m = ∑ p, m p * S.digit p + S.base * ∑ p, m p := by
  simp only [code,weight,mul_add,sum_add_distrib,sum_mul,mul_comm]

theorem digits_lt (m : S.Port → ℕ) (h : ∀ i, m i ≤ S.slots+1) :
    ∑ p, m p * S.digit p < S.base := by
  apply Nat.lt_succ_of_le
  rw [mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)

theorem digit_eq (m : S.Port → ℕ) :
    ∑ p, m p * S.digit p = encode S.slots (m ∘ (Fintype.equivFin S.Port).symm) := by
  rw [encode,← (Fintype.equivFin S.Port).sum_comp]
  simp [digit]

theorem code_test (m : S.Port → ℕ) : S.code m = S.target ↔ ∀ p, m p = 1 := by
  have one : S.target = S.code (fun _ => 1) := by simp [target,code]
  rw [one]
  constructor
  · intro he
    rw [code_eq,code_eq] at he
    have h₁ := digits_lt (S := S) (fun _ => 1) (fun _ => Nat.succ_pos _)
    have hsum : ∑ p, m p ≤ S.slots := by
      by_contra! no
      have ge := Nat.mul_le_mul_left S.base no
      rw [Nat.mul_succ] at ge
      rw [sum_const,card_univ,smul_eq_mul,mul_one] at he
      change _ = _ + S.base * S.slots at he
      omega
    have small (p) : m p ≤ S.slots := (single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
      (mem_univ p)).trans hsum
    have h₂ := digits_lt m (fun p => Nat.le_succ_of_le (small p))
    have h := congrArg (· % S.base) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at h
    rw [digit_eq,digit_eq] at h
    have hs (i : Fin S.slots) : 1 ≤ S.slots := Nat.succ_le_of_lt i.isLt |>.trans'
      (Nat.succ_pos _)
    have same := encode_injective (x := m ∘ (Fintype.equivFin S.Port).symm)
      (y := fun _ => 1) (fun i => small _) hs h
    intro p
    simpa using congrFun same (Fintype.equivFin S.Port p)
  · intro h
    rw [show m = fun _ => 1 from funext h]

def weightAt (S : Net) (u : S.Role) (o : Option S.E) :=
  ∑ p, S.mark u o p * S.weight p

theorem weight_sum (r : P.V → S.Role) (a : S.Act P) :
    ∑ i : P.Flag, S.weightAt (r (P.endpoint i)) (a i.1) = S.code (marks r a) := by
  simp only [weightAt,code,marks,sum_mul]
  rw [sum_comm]

theorem weight_le (u : S.Role) (o : Option S.E) : S.weightAt u o ≤ S.target := by
  apply sum_le_sum
  intro p _
  unfold mark
  split <;> simp

theorem code_le (r : P.V → S.Role) (a : S.Act P) :
    S.code (marks r a) ≤ (P.deg * 2) * S.target := by
  rw [← weight_sum]
  apply (sum_le_sum (s := univ) fun i _ => weight_le _ _).trans_eq
  simp [Pattern.Flag,Pattern.deg]

end Net
end TensorFrontier.Hom
