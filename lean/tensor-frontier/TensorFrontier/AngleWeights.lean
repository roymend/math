import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Interpolating on an angular link

Two nonnegative masses on rays at angle strictly between zero and π
add to a resultant with an intermediate direction. We use an intermediate
value argument, avoiding angle coordinates for the cone itself.
-/
noncomputable section
open Set Real
namespace TensorFrontier.Angles

theorem resultant {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) (hp : d < π) :
    ∃ t ∈ Icc 0 d, ∃ r : ℝ, 0 ≤ r ∧
      r * sin (d-t) = a * sin d ∧ r * sin t = b * sin d ∧
      r^2 = a^2+b^2+2*a*b*cos d := by
  have sd := sin_pos_of_pos_of_lt_pi hd hp
  let f (t : ℝ) := a * sin t - b * sin (d-t)
  have h : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ≤ 0 := by simpa [f] using mul_nonneg hb sd.le
  have h₁ : 0 ≤ f d := by simpa [f] using mul_nonneg ha sd.le
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc hd.le h.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f d) from ⟨h₀,h₁⟩)
  have s : 0 < sin t + sin (d-t) := by
    rcases ht.1.eq_or_lt with rfl|h
    · simpa using sd
    · exact add_pos_of_pos_of_nonneg (sin_pos_of_pos_of_lt_pi h (ht.2.trans_lt hp))
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2) (by linarith))
  let r := (a+b)*sin d/(sin t + sin (d-t))
  have e' := sub_eq_zero.mp e
  have h₁ : r * sin (d-t) = a * sin d := by
    unfold r
    field_simp
    linarith only [e']
  have h₂ : r * sin t = b * sin d := by
    unfold r
    field_simp
    linarith only [e']
  refine ⟨t,ht,r,div_nonneg (mul_nonneg (add_nonneg ha hb) sd.le) s.le,h₁,h₂,?_⟩
  have h₃ : r * cos t = a + b*cos d := by
    apply mul_right_cancel₀ sd.ne'
    rw [sin_sub] at h₁
    linarith only [h₁,congrArg (fun z => z * cos d) h₂]
  calc
    _ = (r * cos t)^2 + (r * sin t)^2 := by
      linarith only [congrArg (fun u => r^2 * u) (sin_sq_add_cos_sq t)]
    _ = _ := by
      rw [h₂,h₃]
      linarith only [congrArg (fun u => b^2 * u) (sin_sq_add_cos_sq d)]

end TensorFrontier.Angles
