import TensorFrontier.Pentagon

/-!
# Selection for polygons of relatively large perimeter

For 8 ≤ m < 12 use the two pentagons with spacings
(m,m,m-1,m-2,5) and (m,m-1,m-1,m-2,6). For m ≥ 12 a single
pentagon suffices. All chosen spacings are diagonal steps.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {P : Seq X} {m : ℕ} {D : ℝ}

private theorem collect_two (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hm : 8 ≤ m) :
    3*f m+3*f (m-1)+2*f (m-2)+f 5+f 6 ≤ 3*∑ i ∈ range (m+1), f i := by
  have h0 : 0 ≤ ∑ i ∈ range (m-2), f i := sum_nonneg fun i _ => hf i
  have h5 : f 5 ≤ ∑ i ∈ range (m-2), f i := single_le_sum (fun i _ => hf i)
    (mem_range.mpr (by omega))
  have h6 : f 6 ≤ ∑ i ∈ range (m-1), f i := single_le_sum (fun i _ => hf i)
    (mem_range.mpr (by omega))
  have a := sum_range_succ f (m-1)
  have b := sum_range_succ f (m-2)
  rw [show m-1+1=m by omega] at a
  rw [show m-2+1=m-1 by omega] at b
  rw [sum_range_succ]
  linarith only [a,b,h0,h5,h6]

private theorem collect_one (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hm : 12 ≤ m) :
    f m+f (m-1)+f (m-2)+f (m-3)+f 8 ≤ ∑ i ∈ range (m+1), f i := by
  have h8 : f 8 ≤ ∑ i ∈ range (m-3), f i := single_le_sum (fun i _ => hf i)
    (mem_range.mpr (by omega))
  have a := sum_range_succ f (m-1)
  have b := sum_range_succ f (m-2)
  have c := sum_range_succ f (m-3)
  rw [show m-1+1=m by omega] at a
  rw [show m-2+1=m-1 by omega] at b
  rw [show m-3+1=m-2 by omega] at c
  rw [sum_range_succ]
  linarith only [a,b,c,h8]

theorem fat (hX : CAT0 X) (h : Period P (2*m+1)) (hm : 8 ≤ m) (bd : Bounded P D)
    (hl : 11*D ≤ 5*length P (2*m+1)) : Selects P m := by
  have hS : 0 ≤ length P (2*m+1) := sum_nonneg fun _ _ => dist_nonneg
  have hm' : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 ≤ 4*(m:ℝ)-1 := by linarith
  have hlen : (2*(m:ℝ)+1)*length P (2*m+1) ≤
      11*((2*(m:ℝ)+1)*(length P (2*m+1)-2*D)) := by
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(m:ℝ)+1 by positivity)]
  apply enough_gaps h (by omega)
  rcases lt_or_ge m 12 with hsmall|hlarge
  · have h1 := five_gaps hX h bd m m (m-1) (m-2) 5 le_rfl le_rfl (by omega)
      (by omega) (by omega) (by omega)
    have h2 := five_gaps hX h bd m (m-1) (m-1) (m-2) 6 le_rfl (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have h3 := collect_two _ (gap_nonneg h) hm
    have hg : 2*(2*(m:ℝ)+1)*length P (2*m+1) ≤ 33*gaps P m := by
      unfold gaps
      linarith only [hlen,h1,h2,h3]
    have he : (m:ℝ) < 12 := by exact_mod_cast hsmall
    have ht : 33*(m:ℝ)*(m-1) ≤ 4*(4*m-1)*(2*m+1) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ht hS,mul_le_mul_of_nonneg_left hg hp]
  · have h1 := five_gaps hX h bd m (m-1) (m-2) (m-3) 8 le_rfl (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have h2 := collect_one _ (gap_nonneg h) hlarge
    have hg : (2*(m:ℝ)+1)*length P (2*m+1) ≤ 11*gaps P m := by
      unfold gaps
      linarith only [hlen,h1,h2]
    have ht : 11*(m:ℝ)*(m-1) ≤ 2*(4*m-1)*(2*m+1) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ht hS,mul_le_mul_of_nonneg_left hg hp]


private theorem three_gaps_seven (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    f 7+f 6+f 5 ≤ ∑ i ∈ range 8, f i := by
  have h : 0 ≤ ∑ i ∈ range 5, f i := sum_nonneg fun i _ => hf i
  rw [sum_range_succ _ 7,sum_range_succ _ 6,sum_range_succ _ 5]
  linarith

theorem fat_seven (hX : CAT0 X) (h : Period P (2*7+1)) (bd : Bounded P D)
    (hl : 11*D ≤ 5*length P (2*7+1)) : Selects P 7 := by
  have hS : 0 ≤ length P (2*7+1) := sum_nonneg fun _ _ => dist_nonneg
  have h1 := five_gaps hX h bd 7 7 6 5 5 le_rfl le_rfl (by decide)
    (by decide) (by decide) (by decide)
  have h2 := five_gaps hX h bd 7 6 6 6 5 le_rfl (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h3 := three_gaps_seven _ (gap_nonneg h)
  apply enough_gaps h (by decide)
  unfold gaps
  norm_num at hS hl h1 h2 h3 ⊢
  linarith


end TensorFrontier.Polygon
