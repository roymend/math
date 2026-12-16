import PrimeBounds.RelativeDouble
import OAI.LinearAlgebra.SpectralBooks.SpectralBookTheorem

/-! # Diagonal prices on a cube and independence from old sites -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "C₁" => coordinateCube ι 1
local notation "C₂" => coordinateCube ι 2
local notation "D₁" => coordinateCubeCorners ι 1
local notation "D₂" => coordinateCubeCorners ι 2


def Chart (b : E → X) : Prop :=
  ∀ u ∈ C₂, ∀ v ∈ C₂, dist (b u) (b v) = dist u v

theorem joint (P : SpectralPlacementPrices K X) (hX : CATZero X) :
    P.JointlyConvexDiagonal hX :=
  P.jointlyConvexDiagonal_of_raw hX (rawDiagonalJointConvexity K)

theorem one_two : C₁ ⊆ C₂ :=
  coordinateCube_one_subset_interior_two.trans interior_subset

theorem corners_one : (↑D₁ : Set E) ⊆ C₁ := by
  rw [← convexHull_coordinateCubeCorners (zero_le_one' ℝ)]
  exact subset_convexHull _ _

theorem corners_two : (↑D₂ : Set E) ⊆ C₂ := by
  rw [← convexHull_coordinateCubeCorners (by norm_num : (0:ℝ) ≤ 2)]
  exact subset_convexHull _ _

omit [Fintype ι] in
theorem center_two : (0 : E) ∈ C₂ := by
  intro i
  simp [Set.mem_Icc]

namespace Chart
variable {b : EuclideanSpace ℝ ι → X} (h : Chart b) (P : SpectralPlacementPrices K X) (hX : CATZero X)

include h hX

theorem flat (S : Finset E) (hs : S.Nonempty) (hS : (S : Set E) ⊆ C₂) :
    P.diagonal (S.image b) = meanWidth S hs :=
  P.flatDiagonalLaw_chart hX (joint P hX) (convex_coordinateCube (by norm_num)) h S hs hS

theorem inner : P.diagonal ((D₁).image b) = innerCubeWidth ι :=
  h.flat P hX D₁ (coordinateCubeCorners_nonempty _ _) (corners_one.trans one_two)

theorem outer : P.diagonal ((D₂).image b) = 2 * innerCubeWidth ι :=
  (h.flat P hX D₂ (coordinateCubeCorners_nonempty _ _) corners_two).trans meanWidth_doubled_cube_corners

theorem absorb (T : Finset X) (hT : (T : Set X) ⊆ b '' C₂) :
    P.diagonal ((D₂).image b ∪ T) = P.diagonal ((D₂).image b) := by
  have HH (t : T) : ∃ u ∈ C₂, b u = t.val := hT t.property
  choose v hv he using HH
  let U := Finset.univ.image v
  have hU : (U : Set E) ⊆ C₂ := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hz
    exact hv t
  have e : U.image b = T := by
    unfold U
    rw [Finset.image_image]
    exact (Finset.image_congr (fun i _ => he i)).trans (image_self _)
  have hco : (U : Set E) ⊆ convexHull ℝ (↑D₂ : Set E) := by
    rw [convexHull_coordinateCubeCorners (by norm_num : (0:ℝ) ≤ 2)]
    exact hU
  have hn := coordinateCubeCorners_nonempty ι 2
  have hsub : (↑(D₂ ∪ U) : Set E) ⊆ C₂ := by
    rw [Finset.coe_union]
    exact union_subset corners_two hU
  have hh := h.flat P hX (D₂ ∪ U) (hn.mono Finset.subset_union_left) hsub
  rw [Finset.image_union, e] at hh
  refine hh.trans (Eq.trans ?_ (h.flat P hX _ hn corners_two).symm)
  convert! meanWidth_union_of_subset_convexHull hn hco using 1
  congr! 3

end Chart

/-- If the cost of adding a whole chart does not drop when an old site
is present, neither does the cost of adding any finite part of it. -/
theorem independent (P : SpectralPlacementPrices K X) (I D T : Finset X) (x : X)
    (hi : I.Nonempty) (hIT : I ⊆ T)
    (hD : P.diagonal (D ∪ T) = P.diagonal D)
    (hcost : P.diagonal (insert x I) + P.diagonal D - P.diagonal I ≤
       P.diagonal (insert x I ∪ D)) :
    P.diagonal (insert x T) = P.diagonal T + (P.diagonal (insert x I) - P.diagonal I) := by
  have sub := P.intersectingSubmodular
  have inc {U V : Finset X} (hu : U.Nonempty) (hv : U ⊆ V) (A : Finset X) :=
    intersectingSubmodular_union_increment sub (fun _ _ _ h => P.diagonal_mono h) hu hv A
  have h₁ := inc hi hIT {x}
  rw [Finset.union_singleton,Finset.union_singleton] at h₁
  have h₂ := inc (hi.mono hIT) (Finset.subset_insert x T) D
  have hm := P.diagonal_mono (Finset.union_subset_union
    (Finset.insert_subset_insert x hIT) (Finset.Subset.refl D))
  rw [Finset.union_comm T,hD] at h₂
  linarith only [h₁,h₂,hm,hcost]

end PrimeBounds
