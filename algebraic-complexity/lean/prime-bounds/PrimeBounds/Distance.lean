import PrimeBounds.Outward

/-! # Reflected distances with prescribed values on the common facet -/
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

variable [DecidableEq ι]

def axis (i : ι) : E := EuclideanSpace.single i 1

@[simp] theorem dot_axis (i : ι) (v : E) : ⟪v, axis i⟫ = v i := by
  simp [axis,EuclideanSpace.inner_single_right]

@[simp] theorem axis_dot (i : ι) (v : E) : ⟪axis i, v⟫ = v i := by
  rw [real_inner_comm,dot_axis]

@[simp] theorem norm_axis (i : ι) : ‖axis i‖ = 1 := by simp [axis]

omit [Fintype ι] in
@[simp] theorem axis_apply (i j : ι) : axis i j = if j = i then 1 else 0 := by
  simp [axis]

theorem plane_sq {p q : E} {i : ι} (h : p i = q i) (r s : ℝ) :
    dist (p + r • axis i) (q + s • axis i) ^ 2 = dist p q ^ 2 + (r-s)^2 := by
  have he : p + r • axis i - (q + s • axis i) = p-q + (r-s) • axis i := by
    rw [sub_smul]; abel
  simp only [dist_eq_norm,he,norm_add_sq_real,real_inner_smul_right,inner_sub_left,dot_axis,
    h,sub_self,mul_zero,add_zero,norm_smul,Real.norm_eq_abs,norm_axis,mul_one,sq_abs]

theorem face_sq {p q : E} {i : ι} (h : p i = q i) (r : ℝ) :
    dist (p + r • axis i) q ^ 2 = dist p q ^ 2 + r ^ 2 := by
  simpa using plane_sq h r 0

omit [DecidableEq ι] in
theorem face_convex (i : ι) : Convex ℝ (upperUnitCubeFacet i) := by
  intro u hu v hv a a₁ ha ha₁ hsum
  refine ⟨(convex_coordinateCube (ι := ι) (zero_le_one' ℝ)) hu.1 hv.1 ha ha₁ hsum, ?_⟩
  simpa [PiLp.add_apply, PiLp.smul_apply, hu.2, hv.2] using hsum

namespace Opened
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
    {b : EuclideanSpace ℝ ι → X} (d : Opened P Q b) (hY : CATZero Y)

include hY in
theorem distance {i : ι} {p q : E} (hp : p ∈ upperUnitCubeFacet i)
    (hint : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) (hq : q ∈ upperUnitCubeFacet i)
    {r s : ℝ} (hr : 0 ≤ r) (hs : s ∈ Icc (0 : ℝ) 1) (x : X)
    (hface : ∀ w ∈ upperUnitCubeFacet i, dist (b w) x ^ 2 = dist w p ^ 2 + r^2) :
    dist (d.old.map x) (d.page (q + s • axis i)) ^ 2 =
      dist p q ^ 2 + (r+s)^2 := by
  have hz := outward_tip_mem_coordinateCube_two hq hs
  change q + s • axis i ∈ C₂ at hz
  have hseg := (face_convex i).segment_subset hp hq
  have hleft (w) (hw : w ∈ segment ℝ p q) :
      dist (d.old.map x) (d.page w) = √(dist p w ^ 2 + r^2) := by
    rw [← d.agree (hseg hw).1,Function.comp_apply,d.old.isometry.dist_eq,dist_comm x,
      dist_comm p,← hface w (hseg hw),Real.sqrt_sq dist_nonneg]
  have hright (w) (hw : w ∈ segment ℝ p q) :
      dist (d.page w) (d.page (q + s • axis i)) = √(dist w q ^ 2 + s^2) := by
    rw [d.iso _ (one_two (hseg hw).1) _ hz, dist_comm w, dist_comm w,
      ← face_sq (hq.2.trans (hseg hw).2.symm), Real.sqrt_sq dist_nonneg]
  have hu := dist_le_reflected_path hr hs.1 d.page hleft hright
  apply le_antisymm ((Real.le_sqrt dist_nonneg (by positivity)).mp hu)
  rw [dist_comm (d.old.map x)]
  have he : dist (q + s • axis i) p ^ 2 = dist p q ^ 2 + s^2 := by
    rw [face_sq (hq.2.trans hp.2.symm),dist_comm q]
  rcases hr.eq_or_lt with rfl|hr'
  · have hx : b p = x := dist_eq_zero.mp (by
      have := hface p hp; rw [dist_self] at this; nlinarith)
    rw [← hx,← Function.comp_apply (f := d.old.map) (g := b), d.agree hp.1,
      d.iso _ hz _ (one_two hp.1),he,zero_add]
  have hf (w) (hw : w ∈ upperUnitCubeFacet i) : dist (b w) x = ‖w - (p + r • axis i)‖ := by
    rw [← dist_eq_norm,dist_comm w]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hface w hw,face_sq (hp.2.trans hw.2.symm),dist_comm p]
  have hlo := d.lower hY hp hint hr' x hf hz
  have hi : ⟪axis i, q + s • axis i - p⟫ = s := by
    simp [inner_sub_right,inner_add_right,real_inner_smul_right, hp.2,hq.2]
  change r^2 + 2*r*⟪axis i, q + s • axis i - p⟫ + ‖q + s • axis i - p‖^2 ≤ _ at hlo
  rw [hi,← dist_eq_norm,he] at hlo
  linarith only [hlo]

end Opened
end PrimeBounds
