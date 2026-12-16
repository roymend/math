import TensorFrontier.CAT
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# A finite variance argument with no barycenter oracle

At step k interpolate a fraction 1/(k+1) toward one sample.
Sum over all possible next samples, and take a step at least as good
as the average. The quadratic estimate telescopes.
-/
noncomputable section
open Finset
namespace TensorFrontier
namespace Variance

variable {X : Type*} [MetricSpace X] {n : ℕ} (p : Fin n → X)

def F (y : X) := ∑ i, dist (p i) y ^ 2
def pairs := ∑ j, F p (p j)

private theorem step_point {x y z : X} {k : ℝ} (hk : 0 ≤ k) (g : Arc y z) :
    (k+1)^2 * dist x (g.pt (1/(k+1)*dist y z))^2 ≤
    (k+1)*k*dist x y^2 + (k+1)*dist x z^2 - k*dist y z^2 := by
  have h := g.compare x
    (show 1/(k+1) ∈ Set.Icc (0:ℝ) 1 from
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩)
  have hk1 : 0 < k+1 := by positivity
  have he := mul_le_mul_of_nonneg_left h (sq_nonneg (k+1))
  refine he.trans (le_of_eq ?_)
  field_simp
  ring

private theorem step (hX : CAT0 X) (hn : 0 < n) (y : X) (k : ℝ) (hk : 0 ≤ k) :
    ∃ z : X, (k+1)^2 * n * F p z ≤ k^2 * n * F p y + (k+1)*pairs p := by
  let g (j : Fin n) := Classical.choice (hX y (p j))
  let z (j : Fin n) := (g j).pt (1/(k+1)*dist y (p j))
  have h (j : Fin n) :
      (k+1)^2 * F p (z j) ≤ (k+1)*k*F p y + (k+1)*F p (p j) - k*n*dist (p j) y^2 := by
    have h0 := sum_le_sum (s := univ)
      (fun i _ => step_point (x := p i) hk (g j))
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, dist_comm y (p j)] at h0
    unfold F z
    rw [dist_comm y (p j)]
    linarith only [h0]
  have h1 := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum] at h1
  change (k+1)^2 * (∑ j, F p (z j)) ≤
    n*((k+1)*k*F p y) + (k+1)*pairs p - k*n*F p y at h1
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun j => F p (z j))
    ⟨⟨0,hn⟩,mem_univ _⟩
  have hmin := sum_le_sum (s := univ) hj
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hmin
  refine ⟨z j, ?_⟩
  linarith only [h1, mul_le_mul_of_nonneg_left hmin (sq_nonneg (k+1))]

theorem iterate (hX : CAT0 X) (hn : 0 < n) (k : ℕ) :
    ∃ z : X, 2*(k:ℝ)^2 * n * F p z ≤ k*(k+1:ℝ)*pairs p := by
  induction k with
  | zero => exact ⟨p ⟨0,hn⟩, by simp⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := step p hX hn y k (by positivity)
    refine ⟨z,?_⟩
    push_cast
    linarith only [hy,hz]

theorem cost_sq (hX : CAT0 X) (hn : 0 < n) {H : ℝ} (hH : 0 ≤ H)
    (price : ∀ y : X, H ≤ ∑ i, dist (p i) y) :
    2*H^2 ≤ pairs p := by
  have b (k : ℕ) (hk : 0 < (k:ℝ)) : (k:ℝ)*(2*H^2 - pairs p) ≤ pairs p := by
    obtain ⟨z,hz⟩ := iterate p hX hn k
    have hc : (∑ i, dist (p i) z)^2 ≤ n*F p z := by
      simpa [F] using sum_mul_sq_le_sq_mul_sq univ
        (fun _ : Fin n => (1:ℝ)) (fun i => dist (p i) z)
    have h := (pow_le_pow_left₀ hH (price z) 2).trans hc
    apply le_of_mul_le_mul_left _ hk
    linarith only [hz, mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))]
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (pairs p / (2*H^2 - pairs p)))
  have hb := (div_lt_iff₀ (sub_pos.mpr h)).mp (lt_of_le_of_lt (le_max_right _ _) hk)
  exact hb.not_ge (b k ((le_max_left _ _).trans_lt hk))

end Variance
end TensorFrontier
