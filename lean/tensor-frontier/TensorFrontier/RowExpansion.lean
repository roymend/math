import TensorFrontier.SubgraphRows

/-! # The half-row subgraph polynomial as an elementary symmetric function -/
noncomputable section
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {n m : ℕ}


def row (i : Fin n) (m : ℕ) : Rect n m := ∏ j, X (i,j)

def block (A : Finset (Fin n)) (m : ℕ) : Rect n m := ∏ i ∈ A, row i m

theorem block_eq (p : Moves n m) :
    (∏ i, ∏ j, if half n m i j then (X (p.1 i,p.2 j) : Rect n m) else 1) =
      block (selection p) m := by
  rw [block, selection, prod_image p.1.injective.injOn, rows, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  unfold half
  split
  · exact Equiv.prod_comp p.2 (fun j => (X (p.1 i,j) : Rect n m))
  · simp

theorem formal_blocks (n m : ℕ) :
    formal (half n m) = C ((autOrder (half n m):ℚ)⁻¹) *
      ∑ p : Moves n m, block (selection p) m := by
  rw [formal,Fintype.sum_prod_type]
  exact congrArg _ (sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => block_eq (σ,τ))

theorem cancel_aut (G : Graph n m) (p : Rect n m) :
    C ((autOrder G:ℚ)⁻¹) * (autOrder G • p) = p := by
  have pos : (autOrder G : ℚ) ≠ 0 := by exact_mod_cast (autOrder_pos G).ne'
  rw [nsmul_eq_mul, ← map_natCast (C : ℚ →+* Rect n m), ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ pos, map_one, one_mul]

theorem normal_half (n : ℕ) (hm : 0 < m) :
    formal (half n m) =
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard (n/2), block A m := by
  have h : ∀ p ∈ (univ : Finset (Moves n m)),
      selection p ∈ (univ : Finset (Fin n)).powersetCard (n/2) :=
    fun p _ => mem_powersetCard.mpr ⟨subset_univ _, selection_size p⟩
  rw [formal_blocks, ← sum_fiberwise_of_maps_to h, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  have eq : (∑ p : Moves n m with selection p = A, block (selection p) m) =
      ∑ _p : Moves n m with selection _p = A, block A m :=
    sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  rw [eq, sum_const, multiplicity hm A (mem_powersetCard.mp ha).2, cancel_aut]

theorem formal_empty (G : Graph n m) (he : n=0 ∨ m=0) : formal G = 1 := by
  have all (i : Fin n) (j : Fin m) : False := by
    have := i.isLt
    have := j.isLt
    omega
  have eq : autOrder G = Fintype.card (Moves n m) := by
    have h (σ : Perm (Fin n)) (τ : Perm (Fin m)) : ∀ i j, G i j ↔ G (σ i) (τ j) :=
      fun i j => (all i j).elim
    calc
      _ = ∑ _p : Moves n m, 1 := by
        rw [autOrder,Fintype.sum_prod_type]
        refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
        split
        · rfl
        · rename_i bad
          exact (bad (h σ τ)).elim
      _ = _ := by simp
  rw [← cancel_aut G (1 : Rect n m), formal, eq]
  have empty (σ : Perm (Fin n)) (τ : Perm (Fin m)) (i : Fin n) (j : Fin m) :
      (if G i j then (X (σ i,τ j) : Rect n m) else 1) = 1 := (all i j).elim
  simp only [empty, prod_const_one, sum_const, card_univ, Moves, Fintype.card_prod,
    mul_smul]

end TensorFrontier.Counting
