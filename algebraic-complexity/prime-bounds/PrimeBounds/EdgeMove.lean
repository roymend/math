import PrimeBounds.Neighbors
/-! # Moving the B factor along the far leg -/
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

variable {i l : Vertex k} {j : Edge k}

namespace Layout
variable (a : Layout k q X) {z u : ℝ} {p : Space k q}

def pointB (j : Edge k) (l : Vertex k) (z : ℝ) :=
  (a.page j).point (z • -reflected j (vertex q l))

theorem page_segment {v : Vertex k} (h : |vertex q v (wall j)| = amp)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 ≤ (z • -reflected j (vertex q v)) (wall j) ∧
      ‖z • -reflected j (vertex q v)‖ ≤ 1 := by
  constructor
  · simp [mul_nonneg hz amp_pos.le]
  · rw [norm_scale (by rw [norm_neg,reflected_norm (norm_vertex _) h]) hz]
    exact hz'

theorem pointB_dist (h : Neighbors i l j) (hz : 0 ≤ z) (hz' : z ≤ 1)
    {x : Space k q} (hx : x (wall j) = 0) (hn : ‖x‖ ≤ 1) :
    dist (a.old x) (a.pointB j l z) = dist x (z • -reflected j (vertex q l)) := by
  have hm := page_segment (q:=q) h.second_abs hz hz'
  rw [pointB,← (a.page j).agree hx hn,(a.page j).iso hx.ge hm.1 hn hm.2]

theorem pointB_center (h : Neighbors i l j) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    dist (a.pointB j l z) a.center = z := by
  rw [center,dist_comm,a.pointB_dist h hz hz' (by simp) (by simp),
    dist_zero_left,norm_scale (by rw [norm_neg,reflected_norm (norm_vertex _) h.second_abs]) hz]

theorem pointB_gain (h : Neighbors i l j) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z*(1+rho+amp^2) - z^2 ≤ a.saving (toes (B j)) (a.pointB j l z) := by
  have h₁ : ‖-reflected j (vertex q i)‖ = 1 := by
    rw [norm_neg,reflected_norm (norm_vertex _) h.first_abs]
  have h₂ : ‖-reflected j (vertex q l)‖ = 1 := by
    rw [norm_neg,reflected_norm (norm_vertex _) h.second_abs]
  have hm := page_segment (q:=q) h.second_abs hz hz'
  rw [a.edge_saving h,placed,placed,pointB,
    (a.page j).iso (by simp [amp_pos.le]) hm.1 h₁.le hm.2,
    (a.page j).iso (by simp [amp_pos.le]) hm.1 h₂.le hm.2]
  have he := short_side h₁ h₂ z
  rw [real_inner_comm,inner_neg_left,inner_neg_right,neg_neg,h.dot] at he
  have hf := short_side h₂ h₂ z
  rw [real_inner_self_eq_norm_sq,h₂] at hf
  linarith

end Layout

end Path
end PrimeBounds
