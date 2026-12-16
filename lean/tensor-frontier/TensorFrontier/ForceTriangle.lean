import TensorFrontier.ForceVariance

/-!
# Testing three forces at once

The test divides by a positive radius only when the proposed bound
is positive. It allows a part of mass zero and arbitrary positions
of coinciding points.
-/
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace
namespace TensorFrontier.Robust

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b c p q r L : ℝ}

def perimeter (y : Fin 3 → E) := dist (y 0) (y 1) + dist (y 1) (y 2) + dist (y 2) (y 0)

def Tests (f : Fin 3 → E) (M : ℝ) :=
  ∀ R : ℝ, 0 ≤ R → ∀ y : Fin 3 → E, (∀ i, ‖y i‖ ≤ R) → perimeter y ≤ R →
    ∑ i, ⟪f i,y i⟫ ≤ R*M

theorem by_variance (f : Fin 3 → E) {M : ℝ} (test : Tests f M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (sum : a+b+c=1)
    (pos : 0 < variance a b c (f 2) (-f 1)) :
    Real.sqrt (variance a b c (f 2) (-f 1)) ≤ M := by
  let x := f 2
  let y := -f 1
  let u := a • (x-bary a b x y)
  let v := b • (y-bary a b x y)
  let R := Real.sqrt (variance a b c x y)
  have hR : 0 < R := Real.sqrt_pos.mpr pos
  have h : ‖u‖+‖v‖+‖u+v‖ ≤ R := sides x y ha hb hc sum
  let z : Fin 3 → E := ![0,-v,u]
  have bnd : ∀ j, ‖z j‖ ≤ R := by
    intro j
    have hu := norm_nonneg u
    have hv := norm_nonneg v
    have huv := norm_nonneg (u+v)
    fin_cases j
    · change ‖(0:E)‖ ≤ R;rw [norm_zero];exact hR.le
    · change ‖-v‖ ≤ R;rw [norm_neg];linarith
    · change ‖u‖ ≤ R;linarith
  have per : perimeter z ≤ R := by
    change dist 0 (-v) + dist (-v) u + dist u 0 ≤ R
    rw [dist_zero_left,norm_neg,dist_comm (-v),dist_eq_norm,sub_neg_eq_add,dist_zero_right]
    linarith
  have eq : (∑ i, ⟪f i,z i⟫) = variance a b c x y := by
    rw [Fin.sum_univ_three]
    change ⟪f 0,(0:E)⟫ + ⟪f 1,-v⟫ + ⟪x,u⟫ = _
    rw [inner_zero_right,zero_add,add_comm,inner_neg_right,← inner_neg_left]
    exact dual x y sum
  have sq : R*R = variance a b c x y := Real.mul_self_sqrt pos.le
  exact (mul_le_mul_iff_right₀ hR).mp (sq.le.trans (eq.ge.trans (test R hR.le z bnd per)))

theorem three_load (f : Fin 3 → E) {M : ℝ} (test : Tests f M)
    (zero : ∑ i, f i = 0) (m : Fin 3 → ℝ)
    (cap : ∀ i, m i ≤ 1/2) (sum : ∑ i, m i = 1) (pos : 0 < L)
    (load : ∀ i, L^2*m i*(1-m i) ≤ ‖f i‖^2) :
    L/4 ≤ M := by
  rw [Fin.sum_univ_three] at zero sum
  have sub : f 2 - -f 1 = -f 0 := by
    rw [sub_neg_eq_add,add_comm]
    exact eq_neg_of_add_eq_zero_right (by simpa only [add_assoc] using zero)
  have h := variance_lower (f 2) (-f 1) (cap 0) (cap 1) (cap 2) sum
    (load 2) (by rw [norm_neg];exact load 1) (by rw [sub,norm_neg];exact load 0)
  have bigger := Real.le_sqrt_of_sq_le ((show (L/4)^2 = L^2/16 by ring).le.trans h)
  refine bigger.trans (by_variance f test ?_ ?_ ?_ ?_ (lt_of_lt_of_le (by positivity) h))
  · linarith [cap 1]
  · linarith [cap 2]
  · linarith [cap 0]
  · linarith


end TensorFrontier.Robust
