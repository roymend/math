import TensorFrontier.SectorPrice

/-!
# An infinitesimal placement with no increase in price

The representative agrees with CurvatureBlowup.ray at unit radius.
Joint geodesic convexity gives the desired estimate at each finite scale.
-/
noncomputable section
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks SiteTensor Set Real
open scoped Classical
namespace TensorFrontier.Sector

variable {F : Type*} [Field F] {X : Type} [MetricSpace X]

open CurvatureBlowup Filter Topology
variable {o x y z : X} {l r k : ℝ → X}

private theorem scale_range (n : ℕ) : scale n ∈ Icc (0:ℝ) 1 :=
  ⟨(scale_pos n).le, inv_le_one_of_one_le₀ (by simp)⟩

private def mark (hl : IsSegment l o x) : Section o where
  val n := ⟨if 1 / ((n:ℝ)+1) ∈ Icc (0:ℝ) 1 then l (1/((n:ℝ)+1)) else o⟩
  bound := by
    refine ⟨dist o x,fun n => ?_⟩
    rw [MetricScale.dist_eq]
    have hs : 1/((n:ℝ)+1) ∈ Icc (0:ℝ) 1 := by simpa [scale] using scale_range n
    simp only [ite_eq_left hs]
    rw [hl.dist_from_source hs,one_div]
    exact le_of_eq (inv_mul_cancel_left₀ (scale_pos n).ne' _)

private theorem mark_eq (hl : IsSegment l o x) (n : ℕ) :
    ((mark hl).val n).val = l (scale n) := by
  have hn : 1/((n:ℝ)+1) ∈ Icc (0:ℝ) 1 := by simpa [scale] using scale_range n
  simp only [mark,ite_eq_left hn,scale]
  rw [one_div]

abbrev zoom (P : SpectralPlacementPrices F X) (o : X) :=
  Book.blowupSpectralPrices ultrafilter scale_pos o P

theorem tri_zoom (P : SpectralPlacementPrices F X) (hl : IsSegment l o x)
    (hr : IsSegment r o y) (hk : IsSegment k o z) :
    tri (zoom P o) (ray hl 1) (ray hr 1) (ray hk 1) ≤ tri P x y z := by
  let v : Fin 3 → Section o := ![mark hl,mark hr,mark hk]
  have lim := Book.tendsto_blowupSpectralPrices ultrafilter scale_pos o P (bit F) v
  have eq : MetricLimit.point ∘ v = ![ray hl 1,ray hr 1,ray hk 1] := by
    funext i; fin_cases i <;> rfl
  rw [eq] at lim
  refine le_of_tendsto lim (Eventually.of_forall fun n => ?_)
  rw [div_le_iff₀ (scale_pos n),mul_comm]
  unfold tri
  apply shrink_price P o _ _ _ (scale_range n)
  · intro i
    fin_cases i
    · exact (congrArg (dist o) (mark_eq hl n)).trans (hl.dist_from_source (scale_range n))
    · exact (congrArg (dist o) (mark_eq hr n)).trans (hr.dist_from_source (scale_range n))
    · exact (congrArg (dist o) (mark_eq hk n)).trans (hk.dist_from_source (scale_range n))
  · have edge {a : ℝ → X} {b : X} (ha : IsSegment a o b) :
        dist (((mark ha).val n).val) b = (1-scale n) * dist o b := by
      rw [mark_eq,← ha.2.1]
      simpa only [ha.2.1,abs_of_nonpos (sub_nonpos.mpr (scale_range n).2),neg_sub] using
        ha.2.2 _ (scale_range n) 1 (by norm_num)
    intro i
    fin_cases i
    · exact edge hl
    · exact edge hr
    · exact edge hk

theorem dist_zoom (hl : IsSegment l o x) (hk : IsSegment k o z) :
    Tendsto (fun n => dist (l (scale n)) (k (scale n)) / scale n)
      (ultrafilter : Filter ℕ) (𝓝 (dist (ray hl 1) (ray hk 1))) := by
  have lim := MetricLimit.tendsto_point_dist (mark hl) (mark hk)
  apply lim.congr
  intro n
  rw [MetricScale.dist_eq,mark_eq,mark_eq,div_eq_inv_mul]

end TensorFrontier.Sector
