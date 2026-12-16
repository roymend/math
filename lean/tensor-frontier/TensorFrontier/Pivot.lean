import TensorFrontier.Clipping

/-!
# Joining the two arcs of an odd polygon

For an oriented split, p is the path of m+1 edges, q the path of m
edges. Both run from c to d. We charge the endpoint with smaller row
on the interior of p. Either orientation of q is allowed.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {P p q : Seq X} {m n t : ℕ}

def Works (P : Seq X) (m : ℕ) (c : X) : Prop :=
  energy P (2*m+1)/2 + ((m:ℝ)-1)*row P (2*m+1) c ≤ m^2*length P (2*m+1)


theorem partition_energy {x y : Seq X} {c : X}
    (part : ∀ f : X → ℝ, (∑ i ∈ range n, f (P i)) =
      f c + (∑ i ∈ range m, f (x i)) + ∑ i ∈ range m, f (y i)) :
    energy P n = 2*row P n c + energy x m + energy y m +
      2*(∑ i ∈ range m, row x m (y i)) := by
  have r (u : X) : row P n u = dist u c + row x m u + row y m u := part (dist u)
  have he (z : Seq X) : (∑ i ∈ range m, row P n (z i)) =
      row z m c + (∑ i ∈ range m, row x m (z i)) + ∑ i ∈ range m, row y m (z i) := by
    simp_rw [r,sum_add_distrib]
    have hc : (∑ i ∈ range m, dist (z i) c) = row z m c :=
      sum_congr rfl fun i _ => dist_comm (z i) c
    rw [hc]
  have hP : energy P n = row P n c + (∑ i ∈ range m, row P n (x i)) +
      ∑ i ∈ range m, row P n (y i) := part (row P n)
  rw [hP,he,he,dist_sum_comm x y,r,dist_self]
  unfold energy
  ring

private theorem join (hX : CAT0 X) {x : Seq X} {K : ℝ}
    (part : ∀ f : X → ℝ, (∑ i ∈ range (2*m+1), f (P i)) =
      (∑ i ∈ range m, f (x i)) + ∑ i ∈ range (m+1), f (q i))
    (total : length P (2*m+1) = K + length q m)
    (farther : m*row x m (q 0) + m*row x m (q m) + energy x m/2 ≤ (m:ℝ)^2*K)
    (choose : row x m (q 0) ≤ row x m (q m)) : Works P m (q 0) := by
  have part' (f : X → ℝ) :
      (∑ i ∈ range (2*m+1), f (P i)) =
      f (q 0) + (∑ i ∈ range m, f (x i)) + ∑ i ∈ range m, f (shift q i) := by
    rw [part,shift_sum]
    ring
  have he := partition_energy part'
  have hrow : row P (2*m+1) (q 0) = row x m (q 0) + row (shift q) m (q 0) := by
    have hr := part' (dist (q 0))
    rwa [dist_self,zero_add] at hr
  have hc := path hX q (row_admissible x m) choose
  unfold Works
  rw [he,hrow,total]
  linarith only [farther,hc,toll_nonneg q m]

/-- Either endpoint works if the longer path has a pivot. -/
theorem pivot (hX : CAT0 X) (ht : 1 ≤ t) (ht' : t ≤ m)
    (h0 : q 0 = p 0) (hm : q m = p (m+1))
    (part : ∀ f : X → ℝ, (∑ i ∈ range (2*m+1), f (P i)) =
      (∑ i ∈ range m, f (shift p i)) + ∑ i ∈ range (m+1), f (q i))
    (total : length P (2*m+1) = length p (m+1) + length q m)
    (hL : dist (p 0) (p (m+1)) ≤ dist (p 0) (p t))
    (hR : dist (p 0) (p (m+1)) ≤ dist (p (m+1)) (p t)) :
    Works P m (p 0) ∨ Works P m (p (m+1)) := by
  have far' := far hX p ht ht' hL hR
  have hn := toll_nonneg p m
  rcases le_total (row (shift p) m (p 0)) (row (shift p) m (p (m+1))) with h|h
  · left
    rw [← h0]
    apply join hX part total
    · rw [h0,hm]; linarith only [far',hn]
    · rwa [h0,hm]
  · right
    have a : rev q m 0 = p (m+1) := by simp [rev,hm]
    have b : rev q m m = p 0 := by simp [rev,h0]
    rw [← a]
    apply join hX (x := shift p) (K := length p (m+1))
    · intro f
      rw [sum_rev,part]
    · rw [length_rev,total]
    · rw [a,b]; linarith only [far',hn]
    · rwa [a,b]

end TensorFrontier.Polygon
