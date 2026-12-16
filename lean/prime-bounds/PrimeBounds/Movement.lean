import PrimeBounds.Travel

/-! # Savings on sending individual indices -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}

def width (k : ℕ) : ℝ := ((2*k+2 : ℕ) : ℝ)

theorem width_one (k : ℕ) : 1 ≤ width k := by unfold width; exact_mod_cast (by omega : 1 ≤ 2*k+2)
theorem width_pos (k : ℕ) : 0 < width k := zero_lt_one.trans_le (width_one _)

theorem ends (k : ℕ) : (Fintype.card (End k) : ℝ) = 2 * width k := by
  simp [End,Leg,Slot,Vertex,Edge,width]
  ring

theorem tangent_line (x : ℝ) : x ≤ 1 + (x^2-1)/2 := by nlinarith [sq_nonneg (x-1)]

theorem short_side {v p : Space k q} (hv : ‖v‖ = 1) (hp : ‖p‖ = 1) (t : ℝ) :
    dist v (t • p) ≤ 1 - t * ⟪p,v⟫ + t^2/2 := by
  apply le_trans (tangent_line _)
  rw [dist_eq_norm,norm_sub_sq_real,hv,norm_smul,hp,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,real_inner_comm]
  exact le_of_eq (by ring)

theorem norm_scale {v : Space k q} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖t • v‖ = t := by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg ht]

theorem Layout.move (a : Layout k q X) {s : Finset (End k)}
    {p : Space k q} (hp : ‖p‖ = 1) (hz : Tangent s p)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    t * ⟪p,V q (mass s)⟫ - width k*t^2 ≤ a.saving s (a.old (t • p)) := by
  have hle : (s.card : ℝ) ≤ 2 * width k := by
    rw [← ends]
    exact_mod_cast Finset.card_le_univ _
  have h : (s.card : ℝ)*(t^2/2) ≤ width k*t^2 := by nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg t)]
  apply le_trans (sub_le_sub_left h _)
  rw [V_mass,inner_sum,Finset.mul_sum,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  rw [a.tangent_dist ((norm_scale hp ht).le.trans hu) (hz.smul t) e he]
  have hd := short_side (oldEnd_norm (q:=q) e) hp t
  unfold oldEnd at *
  linarith

end Path
end PrimeBounds
