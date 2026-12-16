import TensorFrontier.WordSteps

/-!
# Closure of natural-number time bounds
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Machine

def PolynomialTime (f : ℕ → ℕ) := ∃ k d, ∀ n, f n ≤ timeBound k d n

namespace PolynomialTime

variable {f g : ℕ → ℕ}

theorem const (k : ℕ) : PolynomialTime (fun _ => k) :=
  ⟨k,0,by simp [timeBound]⟩

theorem arg : PolynomialTime (fun n => n) :=
  ⟨1,1,by simp [timeBound]⟩

theorem basic (k d : ℕ) : PolynomialTime (timeBound k d) :=
  ⟨k,d,fun _ => le_rfl⟩

theorem add (hf : PolynomialTime f) (hg : PolynomialTime g) :
    PolynomialTime (fun n => f n + g n) := by
  obtain ⟨k,d,h⟩ := hf
  obtain ⟨l,e,t⟩ := hg
  refine ⟨k+l,max d e,fun n => (Nat.add_le_add (h n) (t n)).trans ?_⟩
  rw [timeBound,timeBound,timeBound,Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

theorem mul (hf : PolynomialTime f) (hg : PolynomialTime g) :
    PolynomialTime (fun n => f n * g n) := by
  obtain ⟨k,d,h⟩ := hf
  obtain ⟨l,e,t⟩ := hg
  refine ⟨k*l,d+e,fun n => (Nat.mul_le_mul (h n) (t n)).trans_eq ?_⟩
  rw [timeBound,timeBound,timeBound,Nat.pow_add,Nat.mul_mul_mul_comm]

theorem pow (hf : PolynomialTime f) (d : ℕ) : PolynomialTime (fun n => f n ^ d) := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simpa only [Nat.pow_succ] using mul ih hf

theorem eval (k d : ℕ) (hf : PolynomialTime f) :
    PolynomialTime (fun n => timeBound k d (f n)) :=
  (const k).mul ((hf.add (const 1)).pow d)

end PolynomialTime

end TensorFrontier.Cubic.Hardness.Machine
