import TensorFrontier.RowExpansion

/-! # Interpolation of the elementary symmetric function in row monomials -/
noncomputable section
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {n m : ℕ}


def factor (i : Fin n) (m : ℕ) (t : ℚ) : Rect n m := 1 + row i m * C t

def layer (n m : ℕ) (t : ℚ) : Rect n m := ∏ i : Fin n, factor i m t

def comb (n m : ℕ) (S : Finset ℚ) (c : ℚ → ℚ) : Rect n m :=
  ∑ t ∈ S, layer n m t * C (c t)

theorem layer_expansion (n m : ℕ) (t : ℚ) :
    layer n m t = ∑ A ∈ (univ : Finset (Fin n)).powerset,
      block A m * C (t ^ A.card) := by
  simp only [layer, factor, prod_one_add, prod_mul_distrib, prod_const, map_pow, block]

theorem interpolate_half (n : ℕ) (hm : 0 < m) :
    ∃ S : Finset ℚ, ∃ c : ℚ → ℚ, S.card = n+1 ∧ formal (half n m) = comb n m S c := by
  obtain ⟨S,c,hS,h⟩ := samples (F := ℚ) (n+1) (n/2)
  refine ⟨S,c,hS,?_⟩
  rw [normal_half n hm, powersetCard_eq_filter, sum_filter, comb]
  simp only [layer_expansion, sum_mul, mul_assoc, ← map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have ha : A.card < n + 1 := Nat.lt_succ_of_le (by simpa using card_le_univ A)
  rw [← mul_sum, ← map_sum]
  simp_rw [mul_comm (a := _ ^ _), h A.card ha]
  split <;> simp

end TensorFrontier.Counting
