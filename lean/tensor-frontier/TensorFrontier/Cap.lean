import TensorFrontier.CapStep

/-!
# The path inequality

At step k, k samples have been fixed. Think of the other m-k samples
as still carried by the endpoint. The linear term in `cap` accounts
for the endpoint contribution to the convex function. The within-block
energy uses half the ordered sum.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {m : ℕ} {f : X → ℝ}

def toll (p : Seq X) (k : ℕ) := ∑ i ∈ range k, bonus i * dist (p i) (p (i+1))

theorem toll_nonneg (p : Seq X) (k : ℕ) : 0 ≤ toll p k := by
  refine sum_nonneg fun i _ => mul_nonneg ?_ dist_nonneg
  unfold bonus
  split <;> norm_num

theorem toll_internal (p : Seq X) (k : ℕ) :
    toll p (k+1) = length (shift p) k / 8 := by
  unfold toll length shift
  rw [sum_range_succ']
  simp only [bonus,Nat.add_one_ne_zero,↓reduceIte,zero_mul,add_zero,← mul_sum]
  ring

private def potential (p : Seq X) (m : ℕ) (f : X → ℝ) (k : ℕ) : ℝ :=
  m*row (shift p) k (p 0) + m*((m:ℝ)-k)*dist (p 0) (p k) +
  (∑ i ∈ range k, f (shift p i)) - k*cap f (p 0) (p k) +
  energy (shift p) k/2 + ((m:ℝ)-k)*row (shift p) k (p k) + toll p k

private theorem potential_step (hX : CAT0 X) (p : Seq X) (hf : Admissible m f)
    {k : ℕ} (hk : k < m) :
    potential p m f (k+1) ≤ potential p m f k + (m:ℝ)^2*dist (p k) (p (k+1)) := by
  have h := movement hf hX (p 0) (p k) (p (k+1)) hk
  have hl := row_lip (shift p) k (p (k+1)) (p k)
  rw [dist_comm (p (k+1)) (p k)] at hl
  have b : (k:ℝ) ≤ m := by exact_mod_cast hk.le
  have hc : f (p (k+1)) ≤ cap f (p 0) (p (k+1)) := le_max_right _ _
  unfold potential toll
  rw [row_succ, sum_range_succ, energy_succ, row_succ, sum_range_succ,
    show shift p k = p (k+1) from rfl, dist_self]
  push_cast
  linarith only [h, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr b),hc]

private theorem control (hX : CAT0 X) (p : Seq X) (hf : Admissible m f)
    (k : ℕ) (hk : k ≤ m) : potential p m f k ≤ (m:ℝ)^2*length p k := by
  induction k with
  | zero => simp [potential,toll, row, energy,length]
  | succ k ih =>
    rw [length_succ]
    linarith only [potential_step hX p hf hk, ih (Nat.le_of_succ_le hk)]

/-- A discrete path inequality. There are m samples after the anchor,
the last one being the terminal point. Repetitions are allowed. -/
theorem path (hX : CAT0 X) (p : Seq X) (hf : Admissible m f) (he : f (p 0) ≤ f (p m)) :
    m*row (shift p) m (p 0) + (∑ i ∈ range m, f (shift p i)) - m*f (p m) +
      energy (shift p) m / 2 + toll p m ≤ (m:ℝ)^2*length p m := by
  simpa only [potential,cap,max_eq_right he,sub_self,mul_zero,zero_mul,add_zero]
    using control hX p hf m le_rfl

theorem path_dist (hX : CAT0 X) (p : Seq X) (d : X)
    (he : dist d (p 0) ≤ dist d (p m)) :
    m*row (shift p) m (p 0) + m*row (shift p) m d - m*m*dist d (p m) +
      energy (shift p) m / 2 + toll p m ≤ (m:ℝ)^2*length p m := by
  have h := path hX p (scaled_admissible d m) (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← mul_sum] at h
  unfold row at *
  linarith only [h]

end TensorFrontier.Polygon
