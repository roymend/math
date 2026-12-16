import TensorFrontier.UnitZoom
import TensorFrontier.SpectralSites

/-!
# A side test derived from finite-scale projections

For the cosine we only need its sign and the hinge comparison.
Pythagoras at every positive scale supplies the sign. No choice of
an angle convention or of a space of directions is required.
-/
noncomputable section
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks SiteTensor Set Real
open scoped Classical
namespace TensorFrontier.Sector

variable {F : Type*} [Field F] {X : Type} [MetricSpace X]

open CurvatureBlowup Filter Topology
variable {o x y z : X} {l r k : ℝ → X}

theorem side_price (P : SpectralPlacementPrices F X) (hX : CATZero X)
    (hl : IsSegment l o x) (hr : IsSegment r o y) (hk : IsSegment k o z)
    (ha : 0 < dist o x) (hb : 0 < dist o y) (hR : 0 < dist o z)
    (base : ∀ t ∈ Icc (0:ℝ) 1, dist (l t) (r t) = t*(dist o x + dist o y))
    (perp : ∀ t ∈ Icc (0:ℝ) 1,
      t^2 * (dist o x ^2 + dist o z ^2) ≤ dist (l t) (k t)^2)
    (hP : tri P x y z ≤ 1) :
    Wire.SideTest (dist o x) (dist o y) (dist o z) (dist z x) := by
  obtain ⟨Δ,hΔ,hΔ',_,law⟩ := dist_pair P.sectorBusemann.radial hl hk
  have he : dist (ray hl 1) (ray hk 1) = Δ := by simpa using law 1 zero_le_one
  have hle := hΔ'.trans (dist_triangle x o z)
  rw [dist_comm x o] at hle
  have hge : dist o x ^2 + dist o z ^2 ≤ Δ^2 := by
    rw [← he]
    apply ge_of_tendsto ((dist_zoom hl hk).pow 2)
    refine Eventually.of_forall fun n => ?_
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos (scale_pos n)),mul_comm]
    exact perp _ ⟨(scale_pos n).le, inv_le_one_of_one_le₀ (by simp)⟩
  let c := (dist o x ^2+dist o z ^2-Δ^2) / (2*dist o x*dist o z)
  have hc : -1 ≤ c := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [pow_le_pow_left₀ hΔ hle 2]
  have hc' : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hge]) (by positivity)
  have hcos : Δ^2 = dist o x ^2+dist o z ^2-2*dist o x*dist o z*c := by
    unfold c; rw [mul_div_cancel₀ _ (by positivity)];ring
  refine ⟨c,_,hc,hc',?_,(tri_zoom P hl hr hk).trans hP,?_⟩
  · rw [← hcos,dist_comm z x]
    exact pow_le_pow_left₀ hΔ hΔ' 2
  apply sector_lower (zoom P o) (Book.blowup_catZero hX ultrafilter scale_pos o)
    (ray hl) (ray hk) (ray hr 1) _ _ _ Δ c ha hb hc (hc'.trans zero_le_one)
    (fun _ hs _ ht => dist_same hl hs.1 ht.1)
    (fun _ hs _ ht => dist_same hk hs.1 ht.1)
    (fun s hs => (law s hs.1).trans (mul_comm _ _)) _ _ hcos
  · simpa using dist_opposite hl hr base zero_le_one
  · rw [ray_zero hl hr]; simpa using dist_same hr (le_refl 0) zero_le_one

end TensorFrontier.Sector
