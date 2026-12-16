import TensorFrontier.TrianglePatch

/-!
# A one-step side test in a space with radial sectors

Contract all three marks toward x by a/D, where a is the distance
from x to the base point and D is the full base length. The opposite
mark lands at the base point. The three contracted marks are in one
flat patch, even if the original triangle branches along its base.
-/
noncomputable section
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks SiteTensor Set Real
open scoped Classical
namespace TensorFrontier.Sector

variable {F : Type*} [Field F] {X : Type} [MetricSpace X]

theorem shrink_price (P : SpectralPlacementPrices F X)
    (x : X) {I : Type} [Fintype I] (T : Raw.{0} I F) (u v : I → X)
    {t : ℝ} (ht : t ∈ Icc 0 1)
    (h1 : ∀ i, dist x (v i) = t * dist x (u i))
    (h2 : ∀ i, dist (v i) (u i) = (1-t) * dist x (u i)) :
    P.price T v ≤ t * P.price T u := by
  simpa only [P.collapsed,mul_zero,zero_add] using
    P.price_le_of_common_fraction T (fun _ => x) v u t ht
      (fun i => (dist_comm _ _).trans (h1 i)) h2

theorem contract (P : SpectralPlacementPrices F X) (x y z o w : X) {t : ℝ} (ht : t ∈ Icc 0 1)
    (h1 : dist x o = t * dist x y) (h2 : dist o y = (1-t) * dist x y)
    (h3 : dist x w = t * dist x z) (h4 : dist w z = (1-t) * dist x z) :
    tri P x o w ≤ t * tri P x y z := by
  unfold tri
  apply shrink_price P x _ _ _ ht
  · intro i; fin_cases i <;> simp [h1,h3]
  · intro i; fin_cases i <;> simp [h2,h4]

theorem sector_lower (P : SpectralPlacementPrices F X) (h : CATZero X)
    (l r : ℝ → X) (y : X) (a b R Δ c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : -1 ≤ c) (hc' : c ≤ 1)
    (hl : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (l s) (l t) = |s-t| * a)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (r s) (r t) = |s-t| * R)
    (hsep : ∀ s ∈ Icc (0:ℝ) 1, dist (l s) (r s) = Δ*s)
    (hopp : dist (l 1) y = a+b) (hy : dist (l 0) y = b)
    (hcos : Δ^2 = a^2+R^2-2*a*R*c) :
    (a+b+√(a^2+R^2-2*a*R*c)+√(b^2+R^2+2*b*R*c))/2 ≤ tri P (l 1) y (r 1) := by
  let g : IsGeodesic X := fun x y => ⟨h.segment x y,h.segment_spec x y⟩
  let f := sectorMap g l r
  have fit (p : ℝ × ℝ) (hp : p ∈ Domain) (q : ℝ × ℝ) (hq : q ∈ Domain) :
      dist (f p) (f q) = dist (plane a R c p) (plane a R c q) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [plane_sq _ _ _ hc hc',sectorMap_triangle_dist_sq g P.sectorBusemann P.normRigidity
      zero_lt_one hl hr hsep hp hq,hcos]
    ring
  let t := a/(a+b)
  have ht0 : 0 < t := by unfold t; positivity
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le,(div_le_one (by positivity)).mpr (by linarith)⟩
  have et : t*(a+b) = a := div_mul_cancel₀ _ (by positivity)
  have et' : (1-t)*a = t*b := by linarith
  have hu : ((1,0) : ℝ × ℝ) ∈ Domain := by norm_num [Domain,sectorDomain]
  have hv : ((0,0) : ℝ × ℝ) ∈ Domain := by norm_num [Domain,sectorDomain]
  have hw : ((1-t,t) : ℝ × ℝ) ∈ Domain :=
    ⟨sub_nonneg.mpr ht.2,ht.1,by simpa only [sub_add_cancel] using (show (1:ℝ) ∈ Icc 0 1 by norm_num)⟩
  have ax1 : f (1,0) = l 1 := (sectorMap_axes g hsep zero_le_one (by norm_num)).1
  have ax0 : f (0,0) = l 0 := (sectorMap_axes g hsep le_rfl (by norm_num)).1
  let w := f (1-t,t)
  have bd : dist (l 1) w = Δ*t ∧ dist w (r 1) = Δ*(1-t) := by
    simpa only [sub_add_cancel,w,f] using sectorMap_boundary_dist g hsep hw
  have hΔ : dist (l 1) (r 1) = Δ := by simpa using hsep 1 (by norm_num)
  have hΔ' : 0 ≤ Δ := hΔ ▸ dist_nonneg
  have hd : dist (l 1) (l 0) = a := by simpa using hl 1 (by norm_num) 0 (by norm_num)
  have hlower := on_patch P h f (plane a R c) fit hu hv hw
  rw [ax1,ax0,hd,dist_comm _ (l 1)] at hlower
  have hupper := contract P (l 1) y (r 1) (l 0) w ht
    (by rw [hd,hopp,et]) (by rw [hy,hopp];linarith) (by rw [bd.1,hΔ,mul_comm])
    (by rw [bd.2,hΔ,mul_comm])
  have H : dist (l 0) w ^ 2 = t^2*(b^2+R^2+2*b*R*c) := by
    rw [← ax0,fit _ hv _ hw,plane_sq _ _ _ hc hc']
    dsimp only
    linear_combination ((1-t)*a+t*b+2*t*R*c)*et'
  have hrw : dist (l 0) w = t * √(b^2+R^2+2*b*R*c) := by
    rw [← abs_of_pos ht0,← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (sq_nonneg _),← H,
      Real.sqrt_sq dist_nonneg]
  rw [← hcos,Real.sqrt_sq hΔ']
  rw [hlower,bd.1,hrw] at hupper
  apply le_of_mul_le_mul_left _ ht0
  linarith only [hupper,et]

end TensorFrontier.Sector
