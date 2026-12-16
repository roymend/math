import PrimeBounds.EdgeMove
import PrimeBounds.Gluing

/-! # The label of an adjacent pair and its complement -/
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

theorem pointB_price (P : SpectralPlacementPrices K X) (h : Neighbors i l j)
    (hz : 0 < z) (hz' : z ≤ 1) (hu : 0 ≤ u) (hp : Across j p) :
    2 * P.diagonal {a.old (vertex q i),a.pointB j l z,a.old (u • p)} ≤
      2 + z*(1+rho+amp^2) + z^2/2 + u + u^2/z := by
  let R := reflected j (vertex q i)
  let S := reflected j (vertex q l)
  let m := crossing R S z
  have hR : ‖R‖ = 1 := reflected_norm (norm_vertex _) h.first_abs
  have hS : ‖S‖ = 1 := reflected_norm (norm_vertex _) h.second_abs
  have h₀ : m (wall j) = 0 := crosses (j:=j) (by simp [R,S]) z
  have hm : z/2 ≤ ‖m‖ ∧ ‖m‖ ≤ 1 := cross_norm hR hS h.dot hz hz'
  have eb : dist R m + dist m (z • -S) ≤ 1 + z*(rho+amp^2) + z^2/2 := by
    rw [show m = crossing R S z from rfl,cross_length R S hz]
    have ex := short_side hR (show ‖-S‖ = 1 by simp [hS]) z
    rw [inner_neg_left,real_inner_comm,show ⟪R,S⟫ = _ from h.dot] at ex
    linarith
  have eg := glue_triangles P (a.old (vertex q i)) (a.pointB j l z)
    (a.old (u • p)) (a.old m) a.center
  rw [a.at_origin,norm_vertex,a.pointB_center h hz.le hz',a.at_origin,
    norm_scale hp.1 hu,a.at_origin,a.pointB_dist h hz.le hz' h₀ hm.2,
    a.iso.dist_eq,a.iso.dist_eq,← reflected_dist h.first_abs h₀] at eg
  have em := cross_side hp.1 hp.2 h₀ hz hm.1 (u:=u)
  linarith

end Layout

end Path
end PrimeBounds
