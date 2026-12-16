import TensorFrontier.TripleRank
import TensorFrontier.ForceTriangle
import OAI.Hierarchy.ForcePartition
import OAI.Hierarchy.OneSummandForces
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter

/-!
# Spectral cost of a three-part decomposition

Apply the common supporting functional to all directions of a grouped
rank witness. Each such test is controlled by the semiperimeter of the
three sites. Propagate the discrepancy in the prescribed forces in
the sum of the individual leg norms.
-/
noncomputable section
open OAI OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators RealInnerProductSpace
namespace TensorFrontier.Robust

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {K I H σ : Type} [Field K] [Fintype I]
  {s d t : ℕ} {w L : ℝ}


def gather (c : I → Fin 3) (x : I → Space d) (j : Fin 3) :=
  ∑ i with c i = j, x i

theorem gather_sum (c : I → Fin 3) (x : I → Space d) :
    ∑ j, gather c x j = ∑ i, x i := sum_fiberwise _ _ _

theorem gather_test (c : I → Fin 3) (x : I → Space d) (y : Fin 3 → Space d) :
    ∑ j, ⟪gather c x j,y j⟫ = ∑ i, ⟪x i,y (c i)⟫ := by
  rw [← sum_fiberwise univ c]
  apply sum_congr rfl
  intro j _
  rw [gather,sum_inner]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem log_size (s : ℕ) : 0 ≤ Real.logb 2 s := by
  rcases s with _|s
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos s)

theorem GroupRank.cost {c : I → Fin 3} {T : Values K I t} (h : GroupRank c s T)
    (P : HomogeneousFlat K d) (y : Fin 3 → Space d) :
    P.prices.price (ForceSelection.raw T) (y ∘ c) ≤ perimeter y / 2 * Real.logb 2 s := by
  obtain ⟨A,hA⟩ := h
  have rank := HomogeneousFlat.grouped_restricts_of_cp (ForceSelection.raw T) c s A hA
  have bound := price_le_diagonal_mul_log_rank P.prices
    ((ForceSelection.raw T).group c) y s rank
  rw [P.prices.group _ c y]
  apply bound.trans (mul_le_mul_of_nonneg_right _ (log_size s))
  have all : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [P.prices.price_binaryDiagonal_eq,all]
  apply le_trans _ (P.prices.diagonal_triangle_le_half_perimeter (y 0) (y 1) (y 2))
  apply le_of_eq
  congr 1
  ext
  simp

theorem grouped_test (P : HomogeneousFlat K d) (c : I → Fin 3)
    (x g : I → Space d) {T : Values K I t} (rank : GroupRank c s T)
    (support : ∀ y, ∑ i, ⟪g i,y i⟫ ≤ P.prices.price (ForceSelection.raw T) y)
    (error : ∑ i, ‖g i-x i‖ ≤ L) :
    Tests (gather c x) (Real.logb 2 s/2+L) := by
  intro R hR y hy hp
  rw [gather_test]
  have up := (support (y ∘ c)).trans (rank.cost P y)
  have price := up.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp
    (by norm_num : (0:ℝ) ≤ 2)) (log_size s))
  have diff : ∑ i, ⟪x i,y (c i)⟫ - ∑ i, ⟪g i,y (c i)⟫ ≤ L*R := by
    rw [← sum_sub_distrib]
    apply le_trans _ (mul_le_mul_of_nonneg_right error hR)
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [← inner_sub_left,norm_sub_rev]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hy _) (norm_nonneg _))
  simp only [Function.comp_apply] at price
  linarith


end TensorFrontier.Robust
