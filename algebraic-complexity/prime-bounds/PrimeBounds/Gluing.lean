import PrimeBounds.Movement
import PrimeBounds.Costs

/-! # Joining three triangles along a common edge -/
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

theorem on_pair (P : SpectralPlacementPrices K X) (m o : X) {S T : Finset X}
    (hS : {m,o} ⊆ S) (hT : {m,o} ⊆ T) :
    P.diagonal (S ∪ T) + dist m o ≤ P.diagonal S + P.diagonal T := by
  have h := Finset.subset_inter hS hT
  rw [← P.diagonal_pair]
  exact (add_le_add le_rfl (P.diagonal_mono h)).trans
    (P.intersectingSubmodular ((Finset.insert_nonempty ..).mono h))

theorem glue_triangles (P : SpectralPlacementPrices K X) (x y z m o : X) :
    2 * P.diagonal {x,y,z} ≤
      dist x m + dist m y + dist x o + dist y o + dist z o + dist m z - dist m o := by
  let S : Finset X := {x,m,o}
  let T : Finset X := {y,m,o}
  let U : Finset X := {z,m,o}
  have hs : {m,o} ⊆ S := Finset.subset_insert ..
  have ht : {m,o} ⊆ T := Finset.subset_insert ..
  have hu : {m,o} ⊆ U := Finset.subset_insert ..
  have hx : {x,y,z} ⊆ (S ∪ T) ∪ U := by
    intro p hp
    simp only [S,T,U,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hp ⊢
    tauto
  have e₁ := on_pair P m o hs ht
  have e₂ := on_pair P m o (S:=S ∪ T) (hs.trans Finset.subset_union_left) hu
  have ax := P.diagonal_triangle_le_half_perimeter x m o
  have ay := P.diagonal_triangle_le_half_perimeter y m o
  have az := P.diagonal_triangle_le_half_perimeter z m o
  rw [dist_comm o x] at ax
  rw [dist_comm o y,dist_comm y m] at ay
  rw [dist_comm o z,dist_comm z m] at az
  linarith [P.diagonal_mono hx]

end Path
end PrimeBounds
