import OAI.LinearAlgebra.SpectralBooks.Theorem
import OAI.LinearAlgebra.SpectralBooks.FinitePriceSpace
import TensorFrontier.CAT
import TensorFrontier.RankPrice

/-!
# Placing normalized prices into a metric space

First reparametrize the geodesics from the spectral library by arc length.
Then realize all prices and binary-wire distances at once.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.GraphPrice

variable {n d : ℕ} {F : Type*} [Field F]

open OAI.HyperbolicObstruction Set

theorem arc_length {X : Type*} [MetricSpace X] (h : CATZero X) : CAT0 X := by
  intro a b
  rcases eq_or_ne a b with rfl|hne
  · refine ⟨⟨fun _ => a, rfl, rfl, ?_, ?_⟩⟩
    · intro u hu v hv
      simp at hu hv
      simp [hu,hv]
    · intro x u hu v hv t ht
      simp at hu hv
      rw [hu,hv]
      exact le_of_eq (by ring)
  have hd := dist_pos.mpr hne
  let γ := h.segment a b
  let f (u : ℝ) := γ (u / dist a b)
  have hf : ∀ u ∈ Icc 0 (dist a b), ∀ v ∈ Icc 0 (dist a b), dist (f u) (f v) = |u-v| := by
    intro u hu v hv
    have H (r : ℝ) (hr : r ∈ Icc 0 (dist a b)) : r/dist a b ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hr.1 hd.le,(div_le_one hd).mpr hr.2⟩
    unfold f γ
    rw [(h.segment_spec a b).2.2 _ (H u hu) _ (H v hv),← sub_div,abs_div,abs_of_pos hd,
      div_mul_cancel₀ _ hd.ne']
  refine ⟨⟨f,?_,?_,hf,?_⟩⟩
  · simpa only [f,γ,zero_div] using (h.segment_spec a b).1
  · simpa only [f,γ,div_self hd.ne'] using (h.segment_spec a b).2.1
  · intro x u hu v hv t ht
    have ht' := sub_nonneg.mpr ht.2
    let s := (1-t)*u+t*v
    have hs : s ∈ Icc 0 (dist a b) := by
      refine ⟨add_nonneg (mul_nonneg ht' hu.1) (mul_nonneg ht.1 hv.1),?_⟩
      unfold s
      linarith only [mul_le_mul_of_nonneg_left hu.2 ht',mul_le_mul_of_nonneg_left hv.2 ht.1]
    have hu' : dist (f u) (f s) = t * dist (f u) (f v) := by
      rw [hf u hu s hs,hf u hu v hv,show u-s=t*(u-v) by unfold s;ring,
        abs_mul,abs_of_nonneg ht.1]
    have hv' : dist (f s) (f v) = (1-t) * dist (f u) (f v) := by
      rw [hf s hs v hv,hf u hu v hv,show s-v=(1-t)*(u-v) by unfold s;ring,
        abs_mul,abs_of_nonneg ht']
    have H := h.cn_of_dist x ht hu' hv'
    rwa [hf u hu v hv,sq_abs] at H

theorem placement {I : Type} [Fintype I] [Nonempty I] (φ : Point F I) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y) (x : I → Y),
      CATZero Y ∧ (∀ i j, dist (x i) (x j) = rawWireDistance φ 1 i j) ∧
      ∀ {J : Type} [Fintype J] (T : Raw.{0} J F) (p : J → I),
        Q.price T (x ∘ p) = rawLogPrice φ 1 (T.group p) := by
  obtain ⟨X,mX,P,y,_,hd,hp⟩ := exists_metric_price_realization φ 1 (by norm_num)
  let := mX
  obtain ⟨Y,mY,Q,⟨f⟩,_,hY⟩ := P.exists_complete_catZero_extension
  let := mY
  exact ⟨Y,mY,Q,f.map ∘ y,hY,fun i j => (f.isometry.dist_eq _ _).trans (hd i j),
    fun T p => (f.price T (y ∘ p)).trans (hp T p)⟩

end TensorFrontier.GraphPrice
