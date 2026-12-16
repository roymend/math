import TensorFrontier.Reach
import Mathlib.Algebra.BigOperators.Fin

/-! # Encoding the row vectors by distinct positive orders -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open TensorFrontier.Moments

def encode {m : ℕ} (D : ℕ) (x : Fin m → ℕ) := ∑ i, x i * (D+1)^i.val

theorem encode_injective {m D : ℕ} {x y : Fin m → ℕ} (hx : ∀ i, x i ≤ D)
    (hy : ∀ i, y i ≤ D) (h : encode D x = encode D y) : x = y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have step (z : Fin (m+1) → ℕ) :
        encode D z = z 0 + (D+1) * encode D (fun i : Fin m => z i.succ) := by
      rw [encode,Fin.sum_univ_succ,encode,mul_sum]
      simp [pow_succ,mul_left_comm,mul_comm]
    rw [step, step] at h
    have e := congrArg (· % (D+1)) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hx 0)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hy 0))] at e
    rw [e] at h
    have t := ih (fun i => hx i.succ) (fun i => hy i.succ)
      (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel h))
    funext i
    cases i using Fin.cases with
    | zero => exact e
    | succ i => exact congrFun t i

theorem encode_pos {m : ℕ} (D : ℕ) (x : Fin m → ℕ) (h : ∃ i, 0 < x i) :
    0 < encode D x := by
  obtain ⟨i,h⟩ := h
  exact (Nat.mul_pos h (Nat.pow_pos (Nat.succ_pos D))).trans_le
    (single_le_sum (f := fun j : Fin m => x j * (D+1)^j.val) (fun _ _ => Nat.zero_le _)
      (mem_univ i))

abbrev Vectors (m D : ℕ) := {x : Fin m → Fin (D+1) // ∃ j, 0 < (x j).val}

def vectorOrders (m D : ℕ) : Orders (Vectors m D) where
  val x := encode D (fun i => (x.val i).val)
  pos x := encode_pos D _ x.2
  inj := by
    intro x y e
    have h := encode_injective (x := fun i => (x.val i).val) (y := fun i => (y.val i).val)
      (fun i => Nat.le_of_lt_succ (x.val i).isLt)
      (fun i => Nat.le_of_lt_succ (y.val i).isLt) e
    exact Subtype.ext (funext fun i => Fin.ext (congrFun h i))

end TensorFrontier.Hom
