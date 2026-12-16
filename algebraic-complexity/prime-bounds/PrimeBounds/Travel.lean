import PrimeBounds.Layout
import PrimeBounds.Projection

/-! # Distances from a tangent center -/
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

def oldEnd (q : ℕ) (e : End k) : Space k q := (weight e : ℝ) • vertex q (key e)

@[simp] theorem oldEnd_norm (e : End k) : ‖oldEnd q e‖ = 1 := by
  rcases e with ⟨(_|i|j),b⟩ <;> simp [oldEnd,weight]

theorem neg_flip (v x : Space k q) : dist (-v) x = dist v (-x) := by
  simpa using dist_neg_neg v (-x)

namespace Layout
variable (a : Layout k q X)

def saving (s : Finset (End k)) (p : X) : ℝ := ∑ e ∈ s, (1 - dist (a.site e) p)

theorem placed_dist (j : Edge k) (i : Vertex k)
    (hv : |vertex q i (wall j)| = amp) {x : Space k q} (hx : ‖x‖ ≤ 1) (hz : x (wall j) = 0) :
    dist (a.placed j i) (a.old x) = dist (-vertex q i) x := by
  rw [placed,← (a.page j).agree hz hx,
    (a.page j).iso (by simp [amp_pos.le]) hz.ge
      (by rw [norm_neg,reflected_norm (norm_vertex _) hv]) hx,
    neg_flip,reflected_dist hv (by simp [hz]),neg_flip]

theorem tangent_dist {s : Finset (End k)} {x : Space k q} (hx : ‖x‖ ≤ 1)
    (ht : Tangent s x) (e : End k) (he : e ∈ s) :
    dist (a.site e) (a.old x) = dist (oldEnd q e) x := by
  rcases e with ⟨(_|i|j),b⟩
  · cases b <;> simp [site,oldEnd,key,weight,a.iso.dist_eq]
  · simp [site,oldEnd,key,weight,a.iso.dist_eq]
  · have hz := ht j b he
    cases b <;> simp [site,oldEnd,key,weight]
    · exact a.placed_dist _ _ (by simp [abs_of_pos amp_pos]) hx hz
    · exact a.placed_dist _ _ (by simp [abs_of_pos amp_pos]) hx hz

theorem site_center (e : End k) : dist (a.site e) a.center = 1 := by
  rw [center,a.tangent_dist (s:=Finset.univ) (by simp) (by intro j b _; simp) e
    (Finset.mem_univ _),dist_zero_right,oldEnd_norm]

@[simp] theorem save_center (s : Finset (End k)) : a.saving s a.center = 0 := by
  simp [saving,a.site_center]

theorem save_A (i : Vertex k) : a.saving (toes (A i)) (a.old (vertex q i)) = 2 := by
  simp [saving,toes]

theorem save_union {s t : Finset (End k)} (h : Disjoint s t) (x : X) :
    a.saving (s ∪ t) x = a.saving s x + a.saving t x := Finset.sum_union h

end Layout

end Path
end PrimeBounds
