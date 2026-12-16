import PrimeBounds.Tilt

/-! # An iterated, quantitative polar inequality -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}

namespace Twist

namespace Wedge
variable {P : SpectralPlacementPrices K X} (w : Wedge P)

variable {R : Type} [Fintype R] [Nonempty R] [Fintype A] {U : Four A → K}


def Level (U : Four A → K) (t bound : ℝ) : Prop :=
  h₄ P U w.O (w.off t) w.Y w.Z ≤ bound ∧
  h₄ P U (w.off t) w.O w.Y w.Z ≤ bound

theorem Level.reflect {w : Wedge P} {t b : ℝ} (h : w.Level U t b) :
    w.mirror.Level (rev U) t b := by
  simpa only [Level,mirror_Y,mirror_Z,mirror_off,mirror_O,hrev] using And.symm h

theorem base (H : Lists R U) {t : ℝ} (ht : 0 ≤ t) :
    h₄ P U w.O (w.off t) w.Y w.Z ≤ basic t * fee R :=
  (H.bound P w.O (w.off t) w.Y w.Z w.O).trans
    (mul_le_mul_of_nonneg_right (w.basic_cost ht) (fee_nonneg _))

theorem start (H : Lists R U) {t : ℝ} (ht : 0 ≤ t) : w.Level U t (basic t * fee R) := by
  refine ⟨w.base H ht,?_⟩
  simpa only [mirror_Y,mirror_Z,mirror_off,mirror_O,hrev] using w.mirror.base H.rev ht

variable [CharP K 2]

def onRay (s b : ℝ) := max (allowance s) ((allowance (2*s) + b) / 2)
def improve (s b : ℝ) := (onRay s b + b)/4 + tilted s/2

theorem ray_cost (H : Lists R U) (F : PolarLabels R U) {s b c : ℝ}
    (hs : 0 < s) (hu : 2*s ≤ 1/50) (hc : 0 ≤ c)
    (L : w.Level U (2*s) (b * fee R + c)) :
    max (h₄ P U (w.ray s) w.O w.Y w.Z) (h₄ P U w.O (w.ray s) w.Y w.Z) ≤
      onRay s b * fee R + (c+13) := by
  have hr := fee_nonneg R
  have h1 := h₄_add P U (flip U) w.O (w.off (2*s)) w.Y w.Z w.O
  rw [hflip,dist_self,w.offO (by positivity),w.YO,w.ZO] at h1
  have h2 : h₄ P (polar U) w.O (w.off (2*s)) w.Y w.Z ≤ b * fee R + c + 3 :=
    h1.trans (add_le_add (max_le L.1 L.2) (by linarith))
  have h3 := (F.bound P (w.ray (2*s)) w.Y w.Z).trans
    (mul_le_mul_of_nonneg_right (w.shared (by positivity) hu) hr)
  have h4 := h₄_mid P (polar U) (y:=w.Y) (z:=w.Z)
    (w.ray_half (t:=2*s) (by positivity) (by linarith))
    (w.across (t:=2*s) (by positivity) (by linarith) (w.offO (by positivity)))
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h4
  apply (switch_pair P H (w.ray s) w.O w.Y w.Z
    ((w.rayO hs.le (by linarith)).trans_le (by linarith)) w.YO w.ZO w.YZ).trans
  rw [onRay,max_mul_of_nonneg _ _ hr]
  apply add_le_of_le_sub_right
  refine max_le ?_ ?_
  · have h5 := mul_le_mul_of_nonneg_right (w.shared hs (by linarith)) hr
    linarith! only [h5,hc,le_max_left (allowance s * fee R) ((allowance (2*s)+b)/2 * fee R)]
  · linarith! only [h2,h3,h4,hc,
      le_max_right (allowance s * fee R) ((allowance (2*s)+b)/2 * fee R)]

omit [CharP K 2] in
theorem toward (H : Lists R U) {s b c : ℝ} (hs : 0 < s) (hu : 2*s ≤ 1/50) (hc : 0 ≤ c)
    (L : w.Level U (2*s) (b * fee R + c))
    (hb : h₄ P U (w.ray s) w.O w.Y w.Z ≤ onRay s b * fee R + (c+13)) :
    h₄ P U w.O (w.off s) w.Y w.Z ≤ improve s b * fee R + (c+13) := by
  have ht := (H.bound P (w.tilt s) (w.off s) w.Y w.Z (w.tilt s)).trans
    (mul_le_mul_of_nonneg_right (w.tilt_cost hs.le) (fee_nonneg _))
  have hm := h₄_mid P U (y:=w.Y) (z:=w.Z) (w.ray_half hs.le (by linarith)) (w.off_half hs.le)
  have hn : Half (w.ray (s/2)) w.O (w.tilt s) :=
    w.across (by positivity) (by linarith) (w.tiltO hs.le)
  have hp := h₄_mid P U (y:=w.Y) (z:=w.Z) hn (Half.fixed (w.off s))
  unfold improve
  linarith only [L.1,hb,hm,hp,ht,hc]

theorem step (H : Lists R U) (F : PolarLabels R U) {s b c : ℝ}
    (hs : 0 < s) (hu : 2*s ≤ 1/50) (hc : 0 ≤ c)
    (L : w.Level U (2*s) (b * fee R + c)) :
    w.Level U s (improve s b * fee R + (c+13)) := by
  have h := w.ray_cost H F hs hu hc L
  refine ⟨w.toward H hs hu hc L ((le_max_left ..).trans h),?_⟩
  have h' : h₄ P (rev U) (w.mirror.ray s) w.mirror.O w.mirror.Y w.mirror.Z ≤
      onRay s b * fee R + (c+13) := by
    rw [mirror_O,mirror_Y,mirror_Z,hrev]
    exact (le_max_right ..).trans h
  simpa only [mirror_O,mirror_Y,mirror_Z,mirror_off,hrev] using
    w.mirror.toward H.rev hs hu hc L.reflect h'

end Wedge
end Twist
end PrimeBounds
