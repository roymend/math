import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.Ring

/-!
# Algebraic independence by differentiation

For a polynomial map fixing zero, invertibility of the Jacobian over
the fraction field suffices. We apply this to any list of distinct
positive powers. Specializing the variables to successive powers of two
reduces the determinant to a Vandermonde determinant.
-/

noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {K : Type} [Field K] [CharZero K] {I : Type} [Fintype I]

omit [CharZero K] in
theorem chain (f : I → MvPolynomial I K) (p : MvPolynomial I K) (i : I) :
    pderiv i (aeval f p) = ∑ j, pderiv i (f j) * aeval f (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, sum_add_distrib]
  | mul_X p j ih =>
    rw [map_mul,aeval_X,pderiv_mul,ih,sum_mul]
    simp only [pderiv_mul,map_add,map_mul,aeval_X,mul_add,sum_add_distrib,← mul_assoc]
    congr 1
    simp [pderiv_X,Pi.single_apply, apply_ite,mul_comm]

omit [CharZero K] [Fintype I] in
theorem at_origin (f : I → MvPolynomial I K)
    (h : ∀ i, eval (fun _ => (0:K)) (f i) = 0) (p : MvPolynomial I K) :
    eval (fun _ => (0:K)) (aeval f p) = p.coeff 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,hp,hq]; simp
  | mul_X p j _ => rw [map_mul,aeval_X,map_mul,h,mul_zero]; simp [coeff_mul_X']

theorem independent [DecidableEq I] (f : I → MvPolynomial I K)
    (hf : ∀ i, eval (fun _ => (0:K)) (f i) = 0)
    (hd : (Matrix.of fun i j => pderiv i (f j)).det ≠ 0) :
    AlgebraicIndependent K f := by
  have closed (p : MvPolynomial I K) (h : aeval f p = 0) (j : I) :
      aeval f (pderiv j p) = 0 := by
    have e : (Matrix.of fun i j => pderiv i (f j)).mulVec
        (fun j => aeval f (pderiv j p)) = 0 := by
      funext i
      change (∑ j, pderiv i (f j) * aeval f (pderiv j p)) = 0
      rw [← chain,h,map_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd e) j
  rw [algebraicIndependent_iff]
  intro p hp
  ext d
  change p.coeff d = 0
  induction d using Finsupp.induction₂ generalizing p with
  | zero => rw [← at_origin f hf,hp,map_zero]
  | add_single i a d hd hneq ih =>
    clear hd hneq
    induction a generalizing p with
    | zero => simpa using ih p hp
    | succ a ha =>
      have h := ha (pderiv i p) (closed p hp i)
      rw [coeff_pderiv] at h
      rw [Finsupp.single_add, ← add_assoc]
      exact (mul_eq_zero.mp h).resolve_right (by rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end TensorFrontier.Moments
