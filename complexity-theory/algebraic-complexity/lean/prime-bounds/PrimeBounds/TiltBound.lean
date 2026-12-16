import PrimeBounds.Iterate

/-! # A polynomial exponent gap for the ordered polar problem -/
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


theorem last_level [CharP K 2] (H : Lists R U) (F : PolarLabels R U) :
    w.Level U (1/1600) (16386318713/8192000000 * fee R + 39) := by
  have L : w.Level U (2*(1/400)) (basic (2*(1/400)) * fee R + 0) := by
    rw [add_zero]
    exact w.start H (by norm_num)
  have h₁ := w.step H F (by norm_num) (by norm_num) (by norm_num) L
  norm_num [improve,onRay,basic,allowance,tilted,max_def] at h₁
  rw [show (1:ℝ)/400 = 2*(1/800) by norm_num] at h₁
  have h₂ := w.step H F (by norm_num) (by norm_num) (by norm_num) h₁
  norm_num [improve,onRay,allowance,tilted,max_def] at h₂
  rw [show (1:ℝ)/800 = 2*(1/1600) by norm_num] at h₂
  have h₃ := w.step H F (by norm_num) (by norm_num) (by norm_num) h₂
  norm_num [improve,onRay,allowance,tilted,max_def] at h₃
  exact h₃

def coeff : ℝ := 32770377209 / 16384000000

theorem last_ray [CharP K 2] (H : Lists R U) (F : PolarLabels R U) :
    h₄ P U (w.ray (1/6400)) (w.ray (1/6400)) w.Y w.Z ≤ coeff * fee R + 52 := by
  have l := w.last_level H F
  rw [show (1:ℝ)/1600 = 2*(1/3200) by norm_num] at l
  have h := w.ray_cost H F (by norm_num) (by norm_num) (by norm_num) l
  rw [show onRay (1/3200) (16386318713/8192000000) = coeff by
    norm_num [onRay,allowance,max_def,coeff]] at h
  have e := w.ray_half (t:=1/3200) (by norm_num) (by norm_num)
  norm_num at e
  apply (h₄_mid P U (y:=w.Y) (z:=w.Z) e e.flip).trans
  linarith only [(le_max_left ..).trans h, (le_max_right ..).trans h]

theorem last_label : P.diagonal {w.ray (1/6400),w.Y,w.Z} ≤ coeff ∧
    P.diagonal {w.ray (1/6400),w.Y,w.Z} ≤ 3 := by
  have h : P.diagonal {w.ray (1/6400),w.Y,w.Z} ≤ allowance (1/6400) :=
    w.shared (by norm_num) (by norm_num)
  constructor <;> apply h.trans <;> norm_num [allowance,coeff]

theorem last_wire : dist (w.ray (1/6400)) w.Y + dist (w.ray (1/6400)) w.Z + dist w.Y w.Z =
    4 + 1/3200 := by
  have y : dist w.Y (w.ray (1/6400)) = dist w.Y w.O + 1/6400 :=
    w.opposite _ _ ⟨by norm_num,by norm_num⟩
  have z : dist w.Z (w.ray (1/6400)) = dist w.Z w.O + 1/6400 :=
    w.opposite _ _ ⟨by norm_num,by norm_num⟩
  rw [dist_comm _ w.Y,dist_comm _ w.Z,y,z,w.YO,w.ZO,w.YZ]
  norm_num

end Wedge

open Wedge

def exponent : ℝ := 2 + 1/90000

theorem polar_log [CharP K 2] (fl : Flats K) {R M : Type}
    [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
    {U : Four (M × M) → K} {V : Three (M × M) → K}
    (H : Lists R U) (F : PolarLabels R U) (G : Labels R V)
    (he : cycle = diag U + V) : exponent * fee M ≤ fee R + 28 := by
  obtain ⟨X,m,P,⟨w⟩⟩ := wedge fl
  let x := w.ray (1/6400)
  have h := h₃_add P (diag U) V x w.Y w.Z
  rw [← he,cycle_price,w.last_wire] at h
  have l := (diagonal_price P U x w.Y w.Z).trans (w.last_ray H F)
  have g := (G.bound P x w.Y w.Z).trans
    (mul_le_mul_of_nonneg_right w.last_label.1 (fee_nonneg R))
  have r : (4 + 1/3200) * fee M ≤ coeff * fee R + 55 := by
    linarith only [h,w.last_label.2,max_le l (g.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 52)))]
  unfold coeff at r
  unfold exponent
  linarith only [r,fee_nonneg M]

end Twist
end PrimeBounds
