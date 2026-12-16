import TensorFrontier.Comparison
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Ordered samples and polygonal chains

The length-n block of a sequence always starts at index zero. The walk of
n edges through it uses one additional value at n. Energy counts *ordered*
pairs. This avoids any arbitrary orientation of unordered edges.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X]

abbrev Seq (X : Type*) := ℕ → X

def shift (x : Seq X) : Seq X := fun i => x (i+1)

def rev (x : Seq X) (n : ℕ) : Seq X := fun i => x (n-i)

def length (x : Seq X) (n : ℕ) : ℝ := ∑ i ∈ range n, dist (x i) (x (i+1))

def row (x : Seq X) (n : ℕ) (y : X) : ℝ := ∑ i ∈ range n, dist y (x i)

def energy (x : Seq X) (n : ℕ) : ℝ := ∑ i ∈ range n, row x n (x i)

theorem row_succ (x : Seq X) (n : ℕ) (y : X) :
    row x (n+1) y = row x n y + dist y (x n) := sum_range_succ _ _

theorem energy_succ (x : Seq X) (n : ℕ) :
    energy x (n+1) = energy x n + 2*row x n (x n) := by
  unfold energy
  rw [sum_range_succ]
  simp_rw [row_succ]
  rw [sum_add_distrib]
  have e : (∑ i ∈ range n, dist (x i) (x n)) = row x n (x n) :=
    sum_congr rfl fun _ _ => dist_comm _ _
  rw [e,dist_self]
  ring

theorem length_succ (x : Seq X) (n : ℕ) :
    length x (n+1) = length x n + dist (x n) (x (n+1)) := sum_range_succ _ _

theorem row_lip (x : Seq X) (n : ℕ) (u v : X) :
    row x n u ≤ row x n v + n*dist u v := by
  have h := sum_le_sum (s := range n) fun i _ => dist_triangle u v (x i)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_comm] at h
  exact h

theorem row_convex (x : Seq X) (n : ℕ) {a b : X} (g : Arc a b)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    row x n (g.pt (t*dist a b)) ≤ (1-t)*row x n a + t*row x n b := by
  unfold row
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [dist_comm _ (x i), dist_comm a (x i), dist_comm b (x i)]
  exact g.convex_dist _ ht

theorem energy_expand (x : Seq X) (n : ℕ) :
    energy x n = ∑ i ∈ range n, ∑ j ∈ range n, dist (x i) (x j) := rfl

theorem length_rev (x : Seq X) (n : ℕ) : length (rev x n) n = length x n := by
  unfold length rev
  rw [← sum_range_reflect (fun i => dist (x i) (x (i+1))) n]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [dist_comm, show n-(i+1) = n-1-i by omega, show n-i = n-1-i+1 by omega]

omit [MetricSpace X] in
theorem sum_rev (x : Seq X) (n : ℕ) (f : X → ℝ) :
    (∑ i ∈ range (n+1), f (rev x n i)) = ∑ i ∈ range (n+1), f (x i) := by
  simpa [rev] using sum_range_reflect (fun i => f (x i)) (n+1)

omit [MetricSpace X] in
theorem shift_sum (x : Seq X) (n : ℕ) (f : X → ℝ) :
    (∑ i ∈ range (n+1), f (x i)) = f (x 0) + ∑ i ∈ range n, f (shift x i) := by
  rw [sum_range_succ',add_comm]
  rfl

theorem dist_sum_comm (x y : Seq X) (m n : ℕ) :
    (∑ i ∈ range m, row y n (x i)) = ∑ j ∈ range n, row x m (y j) := by
  unfold row
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => dist_comm _ _

end TensorFrontier.Polygon
