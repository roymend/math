import TensorFrontier.AllPolygon
import TensorFrontier.EdgeSum
import TensorFrontier.InnerMetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MAX(m) in the plane

Here the list is indexed by the cyclic Fin type and the summand is
Tomar's F_k, before formula (25) of version 5. The proof does not
require convexity, distinct vertices or a nonzero perimeter.
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.OddGraph
open Polygon
variable {m : ℕ} {X : Type*} [MetricSpace X] (x : Vertex m → X)

def perimeter : ℝ := ∑ i, dist (x i) (x (i+1))

def complementSum : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ Adj i j), dist (x i) (x j)

theorem perimeter_eq : perimeter x = length (sequence x) (2*m+1) := by
  unfold length perimeter
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [at_fin]
  congr 1
  unfold sequence
  congr 1
  simp [Fin.ext_iff,Fin.val_add,Nat.add_mod_mod]

theorem point_selection (hX : CAT0 X) (hm : 2 ≤ m) :
    ∃ k : Vertex m, 0 ≤ ((m:ℝ)^2 - 1) * perimeter x - complementSum x -
      (m-1:ℝ) * ∑ j, dist (x k) (x j) := by
  obtain ⟨k,hk,le⟩ := max_m hX (periodic x) hm
  refine ⟨⟨k,hk⟩,?_⟩
  have eq : row (sequence x) (2*m+1) (sequence x k) =
      ∑ j, dist (x ⟨k,hk⟩) (x j) := by
    have e : sequence x k = x ⟨k,hk⟩ := at_fin x ⟨k,hk⟩
    rw [row,e,← Fin.sum_univ_eq_sum_range]
    simp
  rw [perimeter_eq,complementSum,← edge_sum x hm,edges,← eq]
  linarith only [le]

/-- Tomar, Proposition 10.4, planar hypothesis MAX(m). -/
theorem planar_max (hm : 2 ≤ m)
    (p : Fin (2*m+1) → EuclideanSpace ℝ (Fin 2)) :
    ∃ k : Fin (2*m+1),
      0 ≤ ((m:ℝ)^2-1) * (∑ i, dist (p i) (p (i+1))) -
        (∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ Adj i j), dist (p i) (p j)) -
        (m-1:ℝ) * ∑ j, dist (p k) (p j) :=
  point_selection p (inner_cat_zero _) hm

end TensorFrontier.OddGraph
