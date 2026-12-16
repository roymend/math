import PrimeBounds.Adjacent
import PrimeBounds.SimpleMoves
import PrimeBounds.Division

/-! # A strict saving for every legal cut -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}

variable (P : SpectralPlacementPrices K X) (a : Layout k q X)

theorem mixed_pair (i : Vertex k) (j : Edge k) :
    Margin P a (toes (A i)) (toes (B j)) (toes (A i) ∪ toes (B j))ᶜ := by
  by_cases h : i = j.castSucc
  · exact adjacent P a (l:=j.succ) (.inl ⟨h,rfl⟩)
  by_cases g : i = j.succ
  · exact adjacent P a (l:=j.castSucc) (.inr ⟨g,rfl⟩)
  exact two_centers P a (no_overlap (not_AB _ _)) (cross_direction q h g rfl)

theorem pair_cut {i j : Slot k} (h : i ≠ j) :
    Margin P a (toes i) (toes j) (toes i ∪ toes j)ᶜ := by
  have he := no_overlap h
  rcases i with i|i <;> rcases j with j|j
  · apply two_centers P a he
    apply big_total
    change 4 ≤ |total (mass (toes (A i) ∪ toes (A j)))|
    change Disjoint (toes (A i)) (toes (A j)) at he
    rw [mass_union he,mass_A,mass_A]
    norm_num
  · exact mixed_pair P a i j
  · rw [Finset.union_comm]
    exact (mixed_pair P a j i).swap
  · apply two_centers P a he
    apply big_total
    change 4 ≤ |total (mass (toes (B i) ∪ toes (B j)))|
    change Disjoint (toes (B i)) (toes (B j)) at he
    rw [mass_union he,mass_B,mass_B]
    norm_num

theorem margins {c : Cut (Slot k)} (h : Legal c) : Margin P a c.a c.b c.c := by
  rcases c with ⟨i,j⟩|⟨s,(i|j)⟩|s
  · simp only [Cut.a,Cut.b,Cut.c,feet_insert,feet_one]
    exact pair_cut P a h
  · obtain ⟨hi,ne,e⟩ := h
    rcases small_direction q (separate s (A i)) ne e with hs|ht
    · exact (one_test P a hs).reverse
    · rw [← rest_mass hi] at ht
      exact one_test P a ht
  · exact False.elim h
  · have hd : Direction q (front s) (mass (front s)) (2+1/25) := by
      apply big_total
      rw [show total (mass (front s)) = -5 from h]
      norm_num
    apply Margin.reverse
    apply two_centers P a
    · exact Finset.disjoint_empty_left _
    · simpa [Cut.a,Cut.c] using hd

end Path
end PrimeBounds
