import TensorFrontier.Segment
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# The median of an odd number of projections

Both ends are treated at once by clamping the ordered median to
[w, D - w]. Ties and a zero defect are allowed throughout.
-/
noncomputable section
open Real Finset
namespace TensorFrontier.Wire

variable {D t w c : ℝ} {m : ℕ}

def clamp (D t w : ℝ) := max w (min t (D-w))

private lemma left_cost (x : Site D) (hs : x.s ≤ t) (ht : t ≤ D) (hd : 1-D ≤ 1/128)
    (hw : 0 ≤ w) (hw' : w ≤ 1/8) (hc : 0 < c) (h : 2048*(1-D) ≤ c*w) :
    x.r (clamp D t w) ≤ clamp D t w + c*(1-D) := by
  let z := clamp D t w
  have hz : w ≤ z := le_max_left _ _
  have hz' : z ≤ D-w := max_le (by linarith) (min_le_right _ _)
  have hz0 := hw.trans hz
  have hzD : z ≤ D := by linarith
  rcases le_or_gt x.s z with a|a
  · exact x.near_left a hzD (by linarith) hc (h.trans (mul_le_mul_of_nonneg_left hz hc.le))
  have he : D-w ≤ z := by
    have hmin : min t (D-w) ≤ z := le_max_right _ _
    exact (min_le_iff.mp hmin).resolve_left (by linarith)
  have hh := x.triangle z hz0 hzD
  rw [abs_of_neg (sub_neg.mpr a)] at hh
  change x.r z ≤ z + c*(1-D)
  linarith [x.coarse hd, mul_nonneg hc.le (sub_nonneg.mpr x.mass.unit)]

private lemma right_cost (x : Site D) (hs : t ≤ x.s) (ht : 0 ≤ t) (hd : 1-D ≤ 1/128)
    (hw : 0 ≤ w) (hw' : w ≤ 1/8) (hc : 0 < c) (h : 2048*(1-D) ≤ c*w) :
    x.r (clamp D t w) ≤ D - clamp D t w + c*(1-D) := by
  let z := clamp D t w
  have hz : w ≤ z := le_max_left _ _
  have hz' : z ≤ D-w := max_le (by linarith) (min_le_right _ _)
  have hz0 := hw.trans hz
  have hzD : z ≤ D := by linarith
  rcases le_or_gt z x.s with a|a
  · exact x.near_right a hz0 (by linarith) hc
      (h.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le))
  have he : z ≤ w := by
    have hor : z ≤ w ∨ z ≤ min t (D-w) := le_max_iff.mp le_rfl
    exact hor.resolve_right (fun h' => a.not_ge ((le_min_iff.mp h').1.trans hs))
  have hh := x.triangle z hz0 hzD
  rw [abs_of_pos (sub_pos.mpr a)] at hh
  change x.r z ≤ D-z + c*(1-D)
  linarith [x.coarse hd, mul_nonneg hc.le (sub_nonneg.mpr x.mass.unit)]

private lemma center_cost (x : Site D) (hd : 1-D ≤ 1/128) (hw : 0 ≤ w) (hw' : w ≤ 1/8) :
    x.r (clamp D x.s w) ≤ √(5*(1-D)/4) + (1-D)/2 + w := by
  have hz : w ≤ clamp D x.s w := le_max_left _ _
  have hz' : clamp D x.s w ≤ D-w := max_le (by linarith) (min_le_right _ _)
  have h := x.triangle _ (hw.trans hz) (show clamp D x.s w ≤ D by linarith)
  refine h.trans (add_le_add x.tube (abs_le.mpr ⟨?_,?_⟩))
  · have : x.s-w ≤ clamp D x.s w := le_max_of_le_right
      (le_min (by linarith) (by linarith [x.right]))
    linarith
  · have : clamp D x.s w ≤ x.s+w := max_le (by linarith [x.left])
      ((min_le_left _ _).trans (by linarith))
    linarith

private lemma sum_const_bound (f : Fin m → ℝ) (a : ℝ) (h : ∀ i, f i ≤ a) :
    ∑ i, f i ≤ (m:ℝ)*a := by
  simpa using (sum_le_sum (s := univ) (fun i _ => h i))

/-- The geometric median costs at most this much, by testing one explicit
point on a diameter. The hypotheses on w and c let the loss be made
arbitrarily small relative to m times the defect. -/
theorem median_bound (x : Fin (m+(m+1)) → Site D) (hd : 1-D ≤ 1/128)
    (hw : 0 ≤ w) (hw' : w ≤ 1/8) (hc : 0 < c) (h : 2048*(1-D) ≤ c*w) :
    ∃ z, 0 ≤ z ∧ z ≤ D ∧
      (∑ i, (x i).r z) ≤ m*D + 2*m*c*(1-D) + √(5*(1-D)/4) + (1-D)/2 + w := by
  let f := fun i => (x i).s
  let π := Tuple.sort f
  let j : Fin (m+(m+1)) := Fin.natAdd m 0
  let t := f (π j)
  let z := clamp D t w
  have hz : w ≤ z := le_max_left _ _
  have hz' : z ≤ D-w := max_le (by linarith) (min_le_right _ _)
  refine ⟨z, hw.trans hz, by linarith, ?_⟩
  rw [← Equiv.sum_comp π (fun i => (x i).r z), Fin.sum_univ_add (a := m) (b := m+1),
    Fin.sum_univ_succ]
  have l := sum_const_bound (fun i : Fin m => (x (π (Fin.castAdd (m+1) i))).r z)
    (z+c*(1-D)) fun i => left_cost _ (t := t)
      (Tuple.monotone_sort f (show Fin.castAdd (m+1) i ≤ j by
        simp [j, Fin.le_def])) (x (π j)).right hd hw hw' hc h
  have r := sum_const_bound (fun i : Fin m => (x (π (Fin.natAdd m i.succ))).r z)
    (D-z+c*(1-D)) fun i => right_cost _ (t := t)
      (Tuple.monotone_sort f (show j ≤ Fin.natAdd m i.succ by
        simp [j, Fin.le_def])) (x (π j)).left hd hw hw' hc h
  have middle : (x (π (Fin.natAdd m 0))).r z ≤ √(5*(1-D)/4)+(1-D)/2+w :=
    center_cost _ hd hw hw'
  linarith only [l,r,middle]

end TensorFrontier.Wire
