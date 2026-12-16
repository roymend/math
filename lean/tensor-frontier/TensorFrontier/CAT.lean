import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Geodesic comparison

Arc length coordinates may be read only in [0, dist a b]. The CN
inequality for points on a geodesic is the usual squared-distance form
of CAT(0) comparison. No completeness or dimension restriction is imposed.
-/
noncomputable section
open Set
namespace TensorFrontier

variable {X : Type*} [MetricSpace X] {a b : X}

/-- A unit speed segment satisfying the CAT(0) comparison inequality
on every subsegment. The segment can have length zero. -/
structure Arc (a b : X) where
  pt : ℝ → X
  start : pt 0 = a
  finish : pt (dist a b) = b
  iso : ∀ u ∈ Icc 0 (dist a b), ∀ v ∈ Icc 0 (dist a b), dist (pt u) (pt v) = |u-v|
  cn : ∀ x : X, ∀ u ∈ Icc 0 (dist a b), ∀ v ∈ Icc 0 (dist a b), ∀ t ∈ Icc (0:ℝ) 1,
    dist x (pt ((1-t)*u+t*v))^2 ≤ (1-t)*(dist x (pt u))^2 + t*(dist x (pt v))^2 -
      t*(1-t)*(u-v)^2

/-- Existence of a comparison geodesic for every ordered pair. -/
def CAT0 (X : Type*) [MetricSpace X] : Prop := ∀ a b : X, Nonempty (Arc a b)

namespace Arc
variable (g : Arc a b)

theorem zero_mem : (0:ℝ) ∈ Icc 0 (dist a b) := ⟨le_rfl,dist_nonneg⟩
theorem end_mem : dist a b ∈ Icc 0 (dist a b) := ⟨dist_nonneg,le_rfl⟩

theorem continuous : ContinuousOn g.pt (Icc 0 (dist a b)) := by
  rw [Metric.continuousOn_iff]
  exact fun u hu ε hε => ⟨ε,hε,fun v hv h => by rwa [g.iso v hv u hu, ← Real.dist_eq]⟩

theorem exists_foot (x : X) :
    ∃ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist x (g.pt s) ≤ dist x (g.pt t) := by
  have hc : ContinuousOn (fun s => dist x (g.pt s)) (Icc 0 (dist a b)) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε,hε, fun v hv h => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hd : dist (g.pt v) (g.pt u) < ε := by
      rwa [g.iso v hv u hu, ← Real.dist_eq]
    constructor
    · linarith [dist_triangle x (g.pt v) (g.pt u)]
    · linarith [dist_triangle x (g.pt u) (g.pt v), dist_comm (g.pt u) (g.pt v)]
  exact isCompact_Icc.exists_isMinOn ⟨0,zero_mem⟩ hc

theorem compare (x : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist x (g.pt (t*dist a b))^2 ≤
    (1-t)*(dist x a)^2 + t*(dist x b)^2 - t*(1-t)*(dist a b)^2 := by
  simpa [g.start,g.finish] using g.cn x 0 zero_mem _ end_mem t ht

theorem unit_compare (x : X) (h : 0 < dist a b) {z : ℝ} (hz : z ∈ Icc 0 (dist a b)) :
    dist a b * dist x (g.pt z)^2 ≤
    (dist a b-z)*(dist x a)^2 + z*(dist x b)^2 - dist a b*z*(dist a b-z) := by
  have ht : z / dist a b ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hz.1 h.le,(div_le_one h).mpr hz.2⟩
  have q := g.compare x ht
  rw [div_mul_cancel₀ _ h.ne'] at q
  field_simp at q
  linarith

private theorem tiny {d c : ℝ} (h : 0 ≤ c)
    (hp : ∀ t : ℝ, 0 < t → t ≤ 1 → d ≤ t*c) : d ≤ 0 := by
  by_contra! hd
  let t := min 1 (d/(2*(c+1)))
  have ht : 0 < t := by unfold t; positivity
  have h1 := hp t ht (min_le_left _ _)
  have h2 := (le_div_iff₀ (show 0 < 2*(c+1) by positivity)).mp
    (show t ≤ d/(2*(c+1)) from min_le_right _ _)
  linarith

/-- Pythagoras at the metric projection, obtained directly from CN. -/
theorem pythagoras (x : X) {s v : ℝ} (hs : s ∈ Icc 0 (dist a b))
    (hmin : ∀ t ∈ Icc 0 (dist a b), dist x (g.pt s) ≤ dist x (g.pt t))
    (hv : v ∈ Icc 0 (dist a b)) :
    (s-v)^2 + dist x (g.pt s)^2 ≤ dist x (g.pt v)^2 := by
  rw [← sub_nonpos]
  apply tiny (sq_nonneg (s-v))
  intro t ht ht'
  have hmem : (1-t)*s + t*v ∈ Icc 0 (dist a b) := by
    have h1 := sub_nonneg.mpr ht'
    constructor
    · exact add_nonneg (mul_nonneg h1 hs.1) (mul_nonneg ht.le hv.1)
    · linarith [mul_le_mul_of_nonneg_left hs.2 h1, mul_le_mul_of_nonneg_left hv.2 ht.le]
  have h := (pow_le_pow_left₀ dist_nonneg (hmin _ hmem) 2).trans
    (g.cn x s hs v hv t ⟨ht.le,ht'⟩)
  apply le_of_mul_le_mul_left _ ht
  linarith

end Arc
end TensorFrontier
