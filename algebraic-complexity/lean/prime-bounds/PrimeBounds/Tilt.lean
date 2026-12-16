import PrimeBounds.Wedge

/-! # The Euclidean endpoint of the tilted interpolation -/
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

def O := w.old 0 0
def Y := w.old 1 0
def Z := w.old (-1) 0
def off (t : ℝ) := w.old 0 t
def tilt (t : ℝ) := w.old (3*t/10) (4*t/10)

def mirror (w : Wedge P) : Wedge P where
  old a b := w.old (-a) b
  ray := w.ray
  plane a b c d := by rw [w.plane]; ring
  along := w.along
  opposite a b {s} h := by simpa using w.opposite (-a) b h
  shared {s} hs hb := by
    simpa [Finset.pair_comm (w.old 1 0) (w.old (-1) 0)] using w.shared hs hb

@[simp] theorem mirror_O : w.mirror.O = w.O := by simp [mirror,O]
@[simp] theorem mirror_Y : w.mirror.Y = w.Z := rfl
@[simp] theorem mirror_Z : w.mirror.Z = w.Y := by simp [mirror,Y,Z]
@[simp] theorem mirror_off (t : ℝ) : w.mirror.off t = w.off t := by simp [mirror,off]

theorem radial_dist (x y r : ℝ) (hr : 0 ≤ r) (he : x^2 + y^2 = r^2) :
    dist (w.old x y) w.O = r := by
  apply (sq_eq_sq₀ dist_nonneg hr).mp
  simpa [O,w.plane] using he

@[simp] theorem YO : dist w.Y w.O = 1 := w.radial_dist _ _ _ zero_le_one (by norm_num)
@[simp] theorem ZO : dist w.Z w.O = 1 := w.radial_dist _ _ _ zero_le_one (by norm_num)
@[simp] theorem YZ : dist w.Y w.Z = 2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2)).mp
  norm_num [Y,Z,w.plane]

theorem offO {t : ℝ} (ht : 0 ≤ t) : dist (w.off t) w.O = t :=
  w.radial_dist _ _ _ ht (by ring)
theorem tiltO {t : ℝ} (ht : 0 ≤ t) : dist (w.tilt t) w.O = t/2 :=
  w.radial_dist _ _ _ (by positivity) (by ring)
theorem rayO {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : dist (w.ray t) w.O = t := by
  rw [dist_comm,O,w.opposite _ _ ⟨ht,ht'⟩,dist_self,zero_add]

theorem ray_half {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Half (w.ray t) (w.ray (t/2)) w.O := by
  rw [Half,w.rayO ht ht',w.rayO (by positivity) (by linarith),
    w.along ⟨by positivity,by linarith⟩ ⟨ht,ht'⟩,abs_of_nonpos (by linarith : t/2-t ≤ 0)]
  constructor <;> ring

theorem off_half {t : ℝ} (ht : 0 ≤ t) : Half w.O (w.off t) (w.off (2*t)) := by
  have hd : dist (w.off t) (w.off (2*t)) = t := by
    apply (sq_eq_sq₀ dist_nonneg ht).mp
    rw [off,off,w.plane]
    ring
  rw [Half,w.offO ht,hd,dist_comm w.O,w.offO (by positivity)]
  exact ⟨rfl,rfl⟩

theorem across {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {x y : ℝ}
    (h : dist (w.old x y) w.O = t) : Half (w.ray t) w.O (w.old x y) := by
  have e : dist (w.old x y) (w.ray t) = t + t := (w.opposite _ _ ⟨ht,ht'⟩).trans (by rw [← h]; rfl)
  rw [Half,dist_comm (w.ray t),e,dist_comm w.O,w.rayO ht ht',
    dist_comm w.O,h,two_mul]
  exact ⟨rfl,rfl⟩

private theorem estimate {x y : ℝ} (h : x^2 = 1+y) : x ≤ 1+y/2 := by
  nlinarith [sq_nonneg (x-1)]

theorem near (t : ℝ) : dist w.Z (w.off t) ≤ 1 + t^2/2 := by
  apply estimate
  rw [Z,off,w.plane]
  ring

def basic (t : ℝ) := 2 + t/2 + t^2/4
def tilted (t : ℝ) := 2 + 186*t/1000 + 7*t^2/16

theorem basic_cost {t : ℝ} (ht : 0 ≤ t) :
    P.diagonal {w.Y,w.O,w.O} + P.diagonal {w.Z,w.off t,w.O} ≤ basic t := by
  have ha := P.diagonal_triangle_le_half_perimeter w.Y w.O w.O
  have hb := P.diagonal_triangle_le_half_perimeter w.Z (w.off t) w.O
  rw [w.YO,dist_self,dist_comm w.O,w.YO] at ha
  rw [w.offO ht,dist_comm w.O,w.ZO] at hb
  unfold basic
  linarith [w.near t]

theorem tilt_cost {t : ℝ} (ht : 0 ≤ t) :
    P.diagonal {w.Y,w.tilt t,w.tilt t} +
      P.diagonal {w.Z,w.off t,w.tilt t} ≤ tilted t := by
  have h1 : dist w.Y (w.tilt t) ≤ 1 + (-6*t/10 + t^2/4)/2 := by
    apply estimate
    rw [Y,tilt,w.plane]
    ring
  have h2 : dist (w.tilt t) w.Z ≤ 1 + (6*t/10 + t^2/4)/2 := by
    apply estimate
    rw [Z,tilt,w.plane]
    ring
  have h3 : dist (w.off t) (w.tilt t) ≤ 672*t/1000 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [off,tilt,w.plane]
    nlinarith [sq_nonneg t]
  have ha := P.diagonal_triangle_le_half_perimeter w.Y (w.tilt t) (w.tilt t)
  have hb := P.diagonal_triangle_le_half_perimeter w.Z (w.off t) (w.tilt t)
  rw [dist_self,dist_comm _ w.Y] at ha
  unfold tilted
  linarith [w.near t]

end Wedge
end Twist
end PrimeBounds
