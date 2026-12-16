import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Products from power sums

An application of Mathlib's Newton identities to an arbitrary
subalgebra. Repeated elements of the multiset have separate positions.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {F B : Type} [Field F] [CharZero F] [CommRing B] [Algebra F B]

theorem elementary {I : Type} [Fintype I] (A : Subalgebra F B) (x : I → B)
    (powers : ∀ r : ℕ, ∑ i, x i ^ r ∈ A) (d : ℕ) :
    aeval x (esymm I F d) ∈ A := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · rw [hd,esymm_zero,map_one]
      exact A.one_mem
    have pe (r : ℕ) : aeval x (psum I F r) ∈ A := by
      simpa only [psum,aeval_sum,map_pow,aeval_X] using powers r
    have e := congrArg (aeval x) (mul_esymm_eq_sum I F d)
    simp only [map_mul,map_natCast,map_pow,map_neg,map_one,aeval_sum] at e
    have ok : (d:B) * aeval x (esymm I F d) ∈ A := by
      rw [e]
      apply A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _)
      apply A.sum_mem
      intro a ha
      exact A.mul_mem (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _)
        (ih _ (mem_filter.mp ha).2)) (pe _)
    have nz : (d:F) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have z := A.mul_mem (A.algebraMap_mem (d:F)⁻¹) ok
    rw [← map_natCast (algebraMap F B) d,← mul_assoc,← map_mul,inv_mul_cancel₀ nz,
      map_one,one_mul] at z
    exact z

theorem product_of_powers (A : Subalgebra F B) (L : Multiset B)
    (powers : ∀ r : ℕ, (L.map (fun x => x^r)).sum ∈ A) : L.prod ∈ A := by
  let x (i : L) : B := i
  have good (r : ℕ) : ∑ i, x i ^ r ∈ A := by
    have h := powers r
    rw [← Multiset.map_univ L (fun z => z ^ r),sum_map_val] at h
    exact h
  have e := elementary A x good (univ : Finset L).card
  rw [aeval_esymm_eq_multiset_esymm,esymm_map_val,powersetCard_self,sum_singleton,
    ← prod_map_val] at e
  rw [Multiset.map_univ_coe] at e
  exact e


end TensorFrontier.Hom.Sym
