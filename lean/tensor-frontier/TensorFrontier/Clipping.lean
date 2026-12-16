import TensorFrontier.Cap

/-!
# Clipping a chain at a pivot

Replace the vertices after the pivot by copies of the pivot. On the
other chain replace those before it, and reverse. This keeps the
block sizes unchanged and makes the cross terms cancel.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {m t : ℕ}

def L (p : Seq X) (t : ℕ) : Seq X := fun i => p (min i t)
def R (p : Seq X) (t : ℕ) : Seq X := fun i => p (max i t)
def back (p : Seq X) (m t : ℕ) := rev (R p t) (m+1)

theorem same_energy {x y : Seq X} {n : ℕ}
    (he : ∀ f : X → ℝ, (∑ i ∈ range n, f (x i)) = ∑ i ∈ range n, f (y i)) :
    energy x n = energy y n := by
  unfold energy
  rw [he (row x n)]
  exact sum_congr rfl fun i _ => he (dist (y i))

theorem toll_eq (p : Seq X) (hm : 0 < m) :
    8*toll p m + dist (p 0) (p 1) = length p m := by
  cases m with
  | zero => omega
  | succ k =>
    rw [toll_internal]
    unfold length shift
    rw [sum_range_succ']
    ring

omit [MetricSpace X] in
theorem back_sum (p : Seq X) (m t : ℕ) (f : X → ℝ) :
    (∑ i ∈ range m, f (shift (back p m t) i)) =
    ∑ i ∈ range m, f (shift (R p t) i) := by
  rw [← sum_range_reflect (fun i => f (shift (R p t) i)) m]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  unfold shift back rev
  rw [show m+1-(i+1) = m-1-i+1 by omega]

private theorem clipped_length (p : Seq X) (m t : ℕ) :
    length (L p t) m + length (R p t) m = length p m := by
  unfold length
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_or_ge i t with h|h
  · simp [L,R,min_eq_left h.le,min_eq_left (show i+1 ≤ t from h),max_eq_right h.le,max_eq_right (show i+1 ≤ t from h)]
  · simp [L,R,min_eq_right h,min_eq_right (show t ≤ i+1 by omega),
      max_eq_left h,max_eq_left (show t ≤ i+1 by omega)]

private theorem clip_lengths (p : Seq X) (ht : 1 ≤ t) (ht' : t ≤ m) :
    length (L p t) m + length (back p m t) m = length p (m+1) := by
  have h := clipped_length p (m+1) t
  rw [length_succ (L p t),← length_rev (R p t)] at h
  have el : L p t m = L p t (m+1) := by
    simp [L,min_eq_right ht',min_eq_right (show t ≤ m+1 by omega)]
  have er : back p m t m = back p m t (m+1) := by
    simp [back,rev,R,max_eq_right ht]
  change length (L p t) m + _ + length (back p m t) (m+1) = _ at h
  rw [length_succ (back p m t),el,er,dist_self,dist_self,add_zero,add_zero] at h
  exact h

private theorem clip_tolls (p : Seq X) (ht : 1 ≤ t) (ht' : t ≤ m) :
    toll (L p t) m + toll (back p m t) m = toll p m := by
  have hm : 0 < m := by omega
  have h1 := toll_eq (L p t) hm
  have h2 := toll_eq (back p m t) hm
  have h3 := clip_lengths p ht ht'
  rw [length_succ p] at h3
  have el : L p t 0 = p 0 := by simp [L]
  have el' : L p t 1 = p 1 := by simp [L,min_eq_left ht]
  have er : back p m t 0 = p (m+1) := by simp [back,rev,R,max_eq_left (show t ≤ m+1 by omega)]
  have er' : back p m t 1 = p m := by simp [back,rev,R,max_eq_left ht']
  rw [el,el'] at h1
  rw [er,er',dist_comm] at h2
  linarith only [h1,h2,h3,toll_eq p hm]

theorem clipped_row (p : Seq X) (m t : ℕ) (y : X) :
    row (shift (L p t)) m y + row (shift (back p m t)) m y =
    row (shift p) m y + m*dist y (p t) := by
  unfold row
  rw [back_sum p m t (dist y),← sum_add_distrib]
  have h : (m:ℝ)*dist y (p t) = ∑ _i ∈ range m, dist y (p t) := by simp
  rw [h,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (i+1) t with h|h
  · simp [shift,L,R,min_eq_left h,max_eq_right h]
  · simp [shift,L,R,min_eq_right h,max_eq_left h,add_comm]

theorem clipped_energy (p : Seq X) (m t : ℕ) :
    energy (shift p) m ≤ energy (shift (L p t)) m + energy (shift (back p m t)) m := by
  rw [same_energy (back_sum p m t)]
  unfold energy row
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold shift L R
  rcases le_total (i+1) t with a|a <;> rcases le_total (j+1) t with b|b
  · simp [min_eq_left a,max_eq_right a,min_eq_left b,max_eq_right b]
  · rw [min_eq_left a,max_eq_right a,min_eq_right b,max_eq_left b]
    exact dist_triangle _ _ _
  · rw [min_eq_right a,max_eq_left a,min_eq_left b,max_eq_right b,add_comm (dist _ _)]
    exact dist_triangle _ _ _
  · simp [min_eq_right a,max_eq_left a,min_eq_right b,max_eq_left b]

/-- A pivot on a path with m interior vertices pays for the distances
to *both* endpoints plus the within-block pair sum. -/
theorem far (hX : CAT0 X) (p : Seq X) (ht : 1 ≤ t) (ht' : t ≤ m)
    (hL : dist (p 0) (p (m+1)) ≤ dist (p 0) (p t))
    (hR : dist (p 0) (p (m+1)) ≤ dist (p (m+1)) (p t)) :
    m*row (shift p) m (p 0) + m*row (shift p) m (p (m+1)) +
      energy (shift p) m / 2 + toll p m ≤ (m:ℝ)^2*length p (m+1) := by
  have el : L p t 0 = p 0 := by simp [L]
  have el' : L p t m = p t := by simp [L,min_eq_right ht']
  have er : back p m t 0 = p (m+1) := by simp [back,rev,R,max_eq_left (show t ≤ m+1 by omega)]
  have er' : back p m t m = p t := by simp [back,rev,R,max_eq_right ht]
  have a := path_dist hX (L p t) (p (m+1)) (m := m) (by rw [el,el',dist_comm _ (p 0)];exact hR)
  have b := path_dist hX (back p m t) (p 0) (m := m) (by rw [er,er'];exact hL)
  rw [el,el'] at a
  rw [er,er'] at b
  linarith only [a,b,clip_tolls p ht ht',clipped_energy p m t,
    congrArg (fun z => (m:ℝ)^2*z) (clip_lengths p ht ht'),
    congrArg (fun z => (m:ℝ)*z) (clipped_row p m t (p 0)),
    congrArg (fun z => (m:ℝ)*z) (clipped_row p m t (p (m+1)))]

end TensorFrontier.Polygon
