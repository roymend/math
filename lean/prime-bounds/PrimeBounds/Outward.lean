import PrimeBounds.OpenCube
import OAI.LinearAlgebra.SpectralBooks.SpectralBookOutward
import OAI.LinearAlgebra.SpectralBooks.CrossDistance
import OAI.LinearAlgebra.SpectralBooks.BookComparison

/-!
# Outward comparison with a point anywhere in the old space

The proof specializes the tangent marginal and supporting inequality
of OpenAI, family 379. Adapted from Book/BookOutward, FacetChart and
CrossDistance (openai/math, Apache-2.0). The old point need not be
in the chart that was doubled.
-/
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

open Book
namespace Opened
variable [DecidableEq ι]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
    {b : EuclideanSpace ℝ ι → X} (d : Opened P Q b) (hY : CATZero Y)
include hY

set_option maxHeartbeats 900000 in
theorem outward (i : ι) (v₀ : LiftSphere E) (x : X) :
    FacetOutwardComparison (widthSphereMeasure v₀) i
      (fun w => dist (d.page w) (d.old.map x)) := by
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have h₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs' : Tendsto s (ω : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀.mono_left hω, Eventually.of_forall hs⟩
  obtain ⟨k,hk⟩ := d.fixed x
  have hm : ∀ ⦃S T : Finset Y⦄, S.Nonempty → S ⊆ T → Q.diagonal S ≤ Q.diagonal T :=
    fun _ _ _ h => Q.diagonal_mono h
  apply facetOutwardComparison_of_contracted_prices Q.diagonal hY.segment d.page
    (d.old.map x) i v₀ Q.intersectingSubmodular hm
    (price_insert_catZero_segment hY Q.intersectingSubmodular hm Q.diagonal_pair)
    (Chart.flat d.iso Q hY) k hk s hs'
  intro y hy _ _ hdiff M hM
  have hl := tendsto_contractedSites_widthIncrement hY ω hω hs h₀ d.iso
    (mem_interior_iff_mem_nhds.mp hy) (d.old.map x) hdiff.hasGradientAt
    D₁ (corners_one.trans one_two) (EuclideanSpace.single i (1 : ℝ)) hM.le Q.diagonal
    Q.diagonal_singleton (fun _ => Q.diagonal_transport)
    (fun a H F hF T hT => blowupDiagonal_flatApexHull Q hY (joint Q hY) ω hs
      (d.page y) a H F hF T hT)
  dsimp only at hl ⊢
  convert hl using 2
  congr!

/-- The old site may even be outside the span of the original cube.
Only its distances on the common facet are used. -/
theorem lower {i : ι} {p : E} (hp : p ∈ upperUnitCubeFacet i)
    (hint : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) {r : ℝ} (hr : 0 < r) (x : X)
    (hface : ∀ w ∈ upperUnitCubeFacet i,
      dist (b w) x = ‖w - (p + r • EuclideanSpace.single i 1)‖)
    {z : E} (hz : z ∈ C₂) :
    r ^ 2 + 2 * r * ⟪EuclideanSpace.single i 1, z - p⟫ + ‖z - p‖ ^ 2 ≤
      dist (d.page z) (d.old.map x) ^ 2 := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let v₀ : LiftSphere E := ⟨horizontal e, mem_sphere_zero_iff_norm.mpr
    (by simp [e, horizontal])⟩
  have hip := coordinateCube_one_subset_interior_two hp.1
  have he : ‖e‖ = 1 := by simp [e]
  have hf (w) (hw : w ∈ upperUnitCubeFacet i) :
      dist (d.page w) (d.old.map x) = ‖w - (p + r • e)‖ := by
    rw [← d.agree hw.1,Function.comp_apply, d.old.isometry.dist_eq,hface w hw]
  have hfp : dist (d.page p) (d.old.map x) = r := by
    rw [hf p hp, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul, he,
      Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hcv := convex_coordinateCube (ι := ι) (by norm_num : 0 ≤ (2 : ℝ))
  have hcat := isCAT0_of_catZero hY
  apply facet_sq_distance_of_outward_integral (widthSphereMeasure v₀)
    (patch_lipschitzOn_dist d.iso (d.old.map x))
    (cat0_patch_convexOn_dist hcat hcv d.iso _) (cat0_patch_strongConvexOn_dist_sq hcat hcv d.iso _)
    hip hr hfp he (isCompact_coordinateCube 1) _ _ (eventually_tangent_line_facet_distance
      one_two hp.2 hint hf) hz
  · intro w hw
    simpa [e, EuclideanSpace.inner_single_left, PiLp.sub_apply, hp.2] using
      sub_nonpos.mpr (hw i).2
  · intro y hy hout hpos hd
    apply d.outward hY i v₀ x y hy _ hpos hd
    simpa [e, EuclideanSpace.inner_single_right, PiLp.sub_apply, hp.2] using hout

end Opened
end PrimeBounds
