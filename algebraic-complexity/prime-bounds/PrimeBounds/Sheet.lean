import PrimeBounds.Distance

/-! # A sheet normal to a subspace of an old flat -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι


def shift (f : E → X) (i : ι) (z : E) := f (z - axis i)

theorem chart_shift {f : E → X} (hf : Isometry f) (i : ι) : Chart (shift f i) := by
  intro u _ v _
  rw [shift,shift,hf.dist_eq,dist_sub_right]

omit [DecidableEq ι] in
theorem abs_coord (v : E) (i : ι) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

theorem shifted_mem {v : E} {i : ι} (hi : 0 ≤ v i) (h : ‖v‖ ≤ 1) :
    v + axis i ∈ coordinateCube ι 2 := by
  intro j
  have ha := abs_le.mp ((abs_coord v j).trans h)
  simp only [Set.mem_Icc,PiLp.add_apply,axis_apply]
  split
  · next hj => subst j; constructor <;> linarith
  · constructor <;> linarith

theorem on_facet {v : E} {i : ι} (hi : v i = 0) (h : ‖v‖ ≤ 1) :
    v + axis i ∈ upperUnitCubeFacet i := by
  refine ⟨?_, by simp [hi]⟩
  intro j
  have ha := abs_le.mp ((abs_coord v j).trans h)
  by_cases hj : j = i
  · subst j; simp [hi]
  · simpa [Set.mem_Icc,hj] using ha

theorem facet_inside {v : E} {i : ι} (h : ‖v‖ < 1) :
    ∀ j, j ≠ i → (v + axis i) j ∈ Ioo (-1 : ℝ) 1 := by
  intro j hj
  simpa [hj,Set.mem_Ioo] using abs_lt.mp ((abs_coord v j).trans_lt h)

namespace Opened
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
    {f : EuclideanSpace ℝ ι → X} {i : ι} (d : Opened P Q (shift f i))

def unitPage (v : E) := d.page (v + axis i)

theorem unitPage_dist {u v : E} (hu : 0 ≤ u i) (hv : 0 ≤ v i)
    (hu' : ‖u‖ ≤ 1) (hv' : ‖v‖ ≤ 1) :
    dist (d.unitPage u) (d.unitPage v) = dist u v := by
  rw [unitPage,unitPage,d.iso _ (shifted_mem hu hu') _ (shifted_mem hv hv'), dist_add_right]

theorem unitPage_agree {v : E} (hi : v i = 0) (h : ‖v‖ ≤ 1) :
    d.unitPage v = d.old.map (f v) := by
  rw [unitPage, ← d.agree (on_facet hi h).1, Function.comp_apply,shift,add_sub_cancel_right]

theorem normal (hY : CATZero Y) (x : X) {p q : E} {r s : ℝ}
    (hp : p i = 0) (hp' : ‖p‖ < 1) (hq : q i = 0) (hq' : ‖q‖ ≤ 1)
    (hr : 0 ≤ r) (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : ∀ w : E, w i = 0 → dist (f w) x ^ 2 = dist w p ^ 2 + r^2) :
    dist (d.old.map x) (d.unitPage (q + s • axis i)) ^ 2 =
      dist p q ^ 2 + (r+s)^2 := by
  have aux (w) (hw : w ∈ upperUnitCubeFacet i) :
      dist (shift f i w) x ^ 2 = dist w (p + axis i) ^ 2 + r^2 := by
    rw [shift, hx _ (by simp [PiLp.sub_apply,hw.2])]
    rw [dist_eq_norm,dist_eq_norm,show w-axis i-p=w-(p+axis i) by abel]
  have hd := d.distance hY (on_facet hp hp'.le) (facet_inside hp')
    (on_facet hq hq') hr hs x aux
  rw [dist_add_right] at hd
  unfold unitPage
  rwa [show q + s • axis i + axis i = q + axis i + s • axis i by abel]

/-- One new ray opposite *every* old ray perpendicular to the same spine. -/
theorem ray (hY : CATZero Y) (x : X) {r s : ℝ} (hr : 0 ≤ r) (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : ∀ w : E, w i = 0 → dist (f w) x ^ 2 = ‖w‖ ^ 2 + r^2) :
    dist (d.old.map x) (d.unitPage (s • axis i)) = r + s := by
  apply (sq_eq_sq₀ dist_nonneg (add_nonneg hr hs.1)).mp
  have hh := d.normal hY x (p := 0) (q := 0) (by simp) (by simp)
    (by simp) (by simp) hr hs (by simpa using hx)
  simpa using hh

end Opened
end PrimeBounds
