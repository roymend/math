import PrimeBounds.Movement

/-!
# The point where a straight segment meets the wall
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}

def crossing (R S : Space k q) (z : ℝ) := (z/(1+z)) • (R-S)

variable {R S : Space k q} {z : ℝ}

theorem crosses {j : Edge k} (h : R (wall j) = S (wall j)) (z : ℝ) :
    crossing R S z (wall j) = 0 := by simp [crossing,h]

theorem cross_norm (hR : ‖R‖ = 1) (hS : ‖S‖ = 1)
    (h : ⟪R,S⟫ = rho + amp^2) (hz : 0 < z) (hz' : z ≤ 1) :
    z/2 ≤ ‖crossing R S z‖ ∧ ‖crossing R S z‖ ≤ 1 := by
  have hi : 1 ≤ ‖R-S‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,hR,hS,h]
    norm_num [rho,amp]
  have hl := norm_sub_le R S
  rw [hR,hS] at hl
  rw [crossing,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ z/(1+z))]
  have hp : 0 < 1+z := by positivity
  constructor
  · have he : z/2 ≤ z/(1+z) := (le_div_iff₀ hp).mpr (by nlinarith)
    exact he.trans (le_mul_of_one_le_right (by positivity) hi)
  · have he : z/(1+z) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    exact (mul_le_mul he hl (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem cross_length (R S : Space k q) (hz : 0 < z) :
    dist R (crossing R S z) + dist (crossing R S z) (z • -S) = dist R (z • -S) := by
  let t := z/(1+z)
  have ht : 0 < t := by unfold t; positivity
  have hp : 0 < 1+z := by positivity
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have he : (1-t)*z = t := by unfold t; field_simp; ring
  have he' : t*z = z-t := by linarith
  have h₁ : R - crossing R S z = (1-t) • (R-z • -S) := by
    change R - t • (R-S) = _
    rw [smul_sub (1-t),smul_smul,he]
    module
  have h₂ : crossing R S z - z • -S = t • (R-z • -S) := by
    change t • (R-S) - _ = _
    rw [smul_sub t R (z • -S),smul_smul,he']
    module
  simp only [dist_eq_norm,h₁,h₂,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg hu]
  ring

/-- The third displacement is normal to the chord. -/
theorem cross_side {j : Edge k} {w p : Space k q} {u : ℝ}
    (hp : ‖p‖ = 1) (hp' : ∀ x : Space k q, x (wall j) = 0 → ⟪p,x⟫ = 0)
    (hw : w (wall j) = 0) (hz : 0 < z) (he : z/2 ≤ ‖w‖) :
    dist w (u • p) ≤ ‖w‖ + u^2/z := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_right,real_inner_comm p w,hp' _ hw,
    norm_smul,hp,mul_one,Real.norm_eq_abs,sq_abs]
  have h : u^2 ≤ 2*‖w‖*(u^2/z) := by
    rw [← mul_div_assoc,le_div_iff₀ hz]
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg u)]
  nlinarith [sq_nonneg (u^2/z)]

end Path
end PrimeBounds
