import TensorFrontier.Quadratic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Two finite interpolation formulas

The first selects the number of inactive positions. Evaluation at u
sees only falling factorials of orders at most u. The second selects
an ordinary coefficient by evaluating a polynomial at natural numbers.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open Polynomial
variable {F : Type} [Field F] [CharZero F]

theorem falling_samples (F : Type) [Field F] [CharZero F] (N a : ℕ) (ha : a ≤ N) :
    ∃ c : ℕ → F, ∀ b : ℕ,
      (∑ u ∈ range (N+1), c u * (u.descFactorial b : F)) = if b=a then 1 else 0 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    choose c hc using fun j (p : j < a) => ih j p (p.le.trans ha)
    let h (i : Fin a) : F := (a.descFactorial i.val : F)
    let r (u : ℕ) : F := if u = a then 1 else 0
    refine ⟨fun u => (a.factorial : F)⁻¹ * (r u - ∑ i : Fin a, h i * c i i.isLt u),
      fun b => ?_⟩
    have e (i : Fin a) : (∑ u ∈ range (N+1), h i * c i i.isLt u * (u.descFactorial b : F)) =
        if b=i.val then h i else 0 := by
      simp_rw [mul_assoc]
      rw [← mul_sum,hc _ _ b]
      split <;> simp
    have base : (∑ u ∈ range (N+1), r u * (u.descFactorial b : F)) = a.descFactorial b := by
      simp [r,ite_mul,show a < N+1 from by omega]
    simp_rw [mul_assoc,sub_mul,sum_mul]
    rw [← mul_sum,sum_sub_distrib,base,sum_comm]
    simp_rw [e]
    by_cases k : b < a
    · have q : (∑ i : Fin a, if b=i.val then h i else 0) = a.descFactorial b := by
        rw [sum_eq_single (⟨b,k⟩ : Fin a)]
        · simp [h]
        · intro i _ hi
          have n : b ≠ i.val := fun g => hi (Fin.ext g.symm)
          simp [n]
        · simp
      simp [q,k.ne]
    have q : (∑ i : Fin a, if b=i.val then h i else 0) = 0 := by
      exact sum_eq_zero fun i _ => by
        have n : b ≠ i.val := by omega
        simp [n]
    rw [q,sub_zero]
    by_cases bq : b = a
    · subst b
      have e : (a.factorial:F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      simp [Nat.descFactorial_self,e]
    simp [bq,Nat.descFactorial_eq_zero_iff_lt.mpr (show a < b by omega)]

theorem integer_samples (F : Type) [Field F] [CharZero F] (N d : ℕ) :
    ∃ c : ℕ → F, ∀ p : F[X], p.natDegree ≤ N →
      (∑ u ∈ range (N+1), c u * p.eval (u : F)) = p.coeff d := by
  let S := range (N+1)
  let v (u : ℕ) := (u : F)
  have hv : Set.InjOn v S := (Nat.cast_injective (R := F)).injOn
  refine ⟨fun u => (Lagrange.basis S v u).coeff d,fun p h => ?_⟩
  have low : p.degree < S.card := by
    rw [show S.card = N+1 by simp [S]]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le h)
  have e := congrArg (fun p : F[X] => p.coeff d)
    (Lagrange.eq_interpolate (v := v) (s := S) hv low)
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul] at e
  simpa only [S,v,mul_comm] using e.symm

end TensorFrontier.Hom.Inj
