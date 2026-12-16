import TensorFrontier.Cycle

/-!
# Sums of chords and their deficits
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {P : Seq X} {n m : ℕ}

def chord (P : Seq X) (n k : ℕ) := ∑ i ∈ range n, dist (P i) (P (i+k))
def gap (P : Seq X) (n k : ℕ) := (k:ℝ)*length P n - chord P n k
def gaps (P : Seq X) (m : ℕ) := ∑ k ∈ range (m+1), gap P (2*m+1) k

theorem chord_add_start (h : Period P n) (s k : ℕ) :
    (∑ i ∈ range n, dist (P (i+s)) (P (i+s+k))) = chord P n k := by
  have b := sum_rotate (f := fun j => dist (P j) (P (j+k))) (n := n)
    (fun i => by dsimp; rw [h,show i+n+k=i+k+n by omega,h]) s
  simpa only [chord,add_comm s] using b

theorem chord_comp (h : Period P n) {k : ℕ} (hk : k ≤ n) :
    chord P n (n-k) = chord P n k := by
  rw [← chord_add_start h k (n-k)]
  unfold chord
  refine sum_congr rfl fun i _ => ?_
  rw [show i+k+(n-k)=i+n by omega,h,dist_comm]

theorem gap_nonneg (h : Period P n) (k : ℕ) : 0 ≤ gap P n k := by
  unfold gap
  apply sub_nonneg.mpr
  induction k with
  | zero => simp [chord]
  | succ k ih =>
    have ht : chord P n (k+1) ≤ chord P n k + chord P n 1 := by
      rw [← chord_add_start h k 1]
      unfold chord
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => by
        rw [← add_assoc]
        exact dist_triangle _ (P (i+k)) _
    change chord P n (k+1) ≤ chord P n k + length P n at ht
    push_cast
    linarith

theorem energy_chords (h : Period P n) :
    energy P n = ∑ k ∈ range n, chord P n k := by
  unfold energy chord
  rw [sum_comm (s := range n) (t := range n)
    (f := fun k i => dist (P i) (P (i+k)))]
  exact sum_congr rfl fun i _ => (h.rotation_sum i (dist (P i))).symm

theorem half_energy (h : Period P (2*m+1)) :
    energy P (2*m+1) / 2 = ∑ k ∈ range (m+1), chord P (2*m+1) k := by
  let f := chord P (2*m+1)
  have hz : f 0 = 0 := by simp [f,chord]
  have e : (∑ i ∈ range (2*m+1), f i) =
      (∑ i ∈ range (m+1), f i) + ∑ i ∈ range m, f (m+1+i) := by
    rw [← sum_range_add, show m+1+m=2*m+1 by omega]
  have q : (∑ i ∈ range m, f (m+1+i)) = ∑ i ∈ range (m+1), f i := by
    rw [sum_range_succ',hz,add_zero,← sum_range_reflect (fun i => f (i+1)) m]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show m+1+i=2*m+1-(m-1-i+1) by omega]
    exact chord_comp h (by omega)
  rw [energy_chords h]
  change (∑ i ∈ range (2*m+1), f i)/2 = ∑ i ∈ range (m+1), f i
  rw [e,q]; ring

theorem gaps_eq (h : Period P (2*m+1)) :
    gaps P m = (m:ℝ)*(m+1)/2*length P (2*m+1) - energy P (2*m+1)/2 := by
  unfold gaps gap
  rw [sum_sub_distrib,← sum_mul,half_energy h]
  have hh : (∑ i ∈ range (m+1), (i:ℝ)) = (m:ℝ)*(m+1)/2 := by
    clear h
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring
  rw [hh]

/-- Exact averaging threshold. -/
theorem enough_gaps (h : Period P (2*m+1)) (hm : 1 ≤ m)
    (hg : (m:ℝ)*(m-1)*length P (2*m+1) ≤ 2*(4*m-1)*gaps P m) :
    Selects P m := by
  obtain ⟨i,_,hi⟩ := exists_min_image (range (2*m+1)) (fun i => row P (2*m+1) (P i))
    ⟨0,mem_range.mpr (by omega)⟩
  have hrow := sum_le_sum (s := range (2*m+1)) hi
  rw [sum_const,card_range,nsmul_eq_mul] at hrow
  change _ ≤ energy P (2*m+1) at hrow
  push_cast at hrow
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [gaps_eq h] at hg
  refine ⟨i,?_⟩
  unfold Works
  apply le_of_mul_le_mul_left _ (show 0 < 2*(m:ℝ)+1 by positivity)
  linarith only [hg,mul_le_mul_of_nonneg_left hrow (sub_nonneg.mpr hp)]

end TensorFrontier.Polygon
