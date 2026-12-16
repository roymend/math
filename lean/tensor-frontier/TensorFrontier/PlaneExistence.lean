import TensorFrontier.OddPlane
import OAI.LinearAlgebra.SpectralBooks.EveryField

/-!
# Worst-format growth over every field

Only the proof of the existence of the plane uses the upstream
all-field theorem. The upper estimate is independent of this module.
-/
noncomputable section
namespace TensorFrontier.Wire
open OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks

theorem plane (F : Type*) [Field F] : HasSpectralFlat F 2 :=
  ⟨(matrix_spectral_plane F).choose⟩

theorem lower_every_field (F : Type*) [Field F] {m : ℕ} (hm : 1 ≤ m) :
    (m:ℝ)^2 / Real.sqrt ((m:ℝ)^2-1/4) ≤ sigma F (2*m+1) :=
  Format.triangle_lower (plane F) hm

/-- Uniform liminf and limsup estimates in epsilon form. -/
theorem odd_growth {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (F : Type*) [Field F],
      1/8 ≤ (m:ℝ)*(sigma F (2*m+1)-m) ∧
      (m:ℝ)*(sigma F (2*m+1)-m) ≤ 5/16+ε := by
  obtain ⟨M,hM⟩ := growth_of_plane hε
  exact ⟨M,fun m hm F _ => hM m hm F (plane F)⟩

/-- Zhou, Problem 8.3, order of the excess in odd order. -/
theorem problem_8_3 :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (F : Type*) [Field F],
      1/(8*(m:ℝ)) ≤ sigma F (2*m+1)-m ∧ sigma F (2*m+1)-m ≤ 1/(2*(m:ℝ)) := by
  obtain ⟨M,hM⟩ := odd_growth (show (0:ℝ) < 3/16 by norm_num)
  refine ⟨M+1,?_⟩
  intro m hm F _
  obtain ⟨lo,hi⟩ := hM m (by omega) F
  have hpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> linarith

open Filter Asymptotics

/-- The usual big-Theta notation for the excess in Problem 8.3. -/
theorem theta (F : Type*) [Field F] :
    (fun m : ℕ => sigma F (2*m+1) - m) =Θ[atTop] (fun m : ℕ => 1 / (m:ℝ)) := by
  obtain ⟨M,hM⟩ := problem_8_3
  have main : ∀ᶠ m : ℕ in atTop,
      ‖sigma F (2*m+1) - m‖ ≤ 1 * ‖1/(m:ℝ)‖ ∧
      ‖1/(m:ℝ)‖ ≤ 8 * ‖sigma F (2*m+1) - m‖ := by
    filter_upwards [eventually_ge_atTop (M+1)] with m hm
    have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    obtain ⟨lo,hi⟩ := hM m (by omega) F
    have nonneg : 0 ≤ sigma F (2*m+1) - m := le_trans (by positivity) lo
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nonneg,abs_of_pos (by positivity)]
    rw [div_le_iff₀ (by positivity)] at lo
    rw [le_div_iff₀ (by positivity)] at hi
    rw [one_mul,le_div_iff₀ pos,div_le_iff₀ pos]
    constructor <;> linarith only [lo,hi]
  exact ⟨IsBigO.of_bound 1 (main.mono fun _ h => h.1),
    IsBigO.of_bound 8 (main.mono fun _ h => h.2)⟩

end TensorFrontier.Wire
