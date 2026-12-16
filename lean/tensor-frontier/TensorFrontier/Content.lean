import TensorFrontier.Selection

/-!
# The quadratic mass functional and the cycle-complement inequality

C(d) is written homogeneously. Dividing all weights by their sum gives
Tomar's formula with a probability vector. No attainment is needed.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon

variable {X : Type*} [MetricSpace X] {P : Seq X} {n m k : ℕ} {C D : ℝ}

def mass (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, w i

def quad (P : Seq X) (n : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ range n, w i * ∑ j ∈ range n, w j * dist (P i) (P j)

def values (P : Seq X) (n : ℕ) : Set ℝ :=
  {v | ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < mass w n ∧ v = 2*quad P n w/(mass w n)^2}

def content (P : Seq X) (n : ℕ) := sSup (values P n)

def MassBound (P : Seq X) (n : ℕ) (C : ℝ) : Prop :=
  ∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) → 0 < mass w n → 2*quad P n w ≤ C*(mass w n)^2

theorem quad_bound (bd : Bounded P D) (n : ℕ) (w : ℕ → ℝ) (h : ∀ i, 0 ≤ w i) :
    quad P n w ≤ D*(mass w n)^2 := by
  have ht (i : ℕ) : (∑ j ∈ range n, w j * dist (P i) (P j)) ≤ (∑ j ∈ range n, w j)*D := by
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bd i j) (h j)
  unfold quad mass
  refine le_trans (sum_le_sum (s := range n) fun i _ => mul_le_mul_of_nonneg_left (ht i) (h i)) ?_
  rw [← sum_mul]
  exact le_of_eq (by ring)

theorem content_bound (h : Period P n) (hn : 0 < n) : MassBound P n (content P n) := by
  obtain ⟨s,r,_,hd⟩ := h.diameter hn
  have b : BddAbove (values P n) := by
    refine ⟨2*dist (P s) (P (s+r)),?_⟩
    rintro _ ⟨w,hw,hp,rfl⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [quad_bound hd n w hw]
  intro w hw hp
  rw [← div_le_iff₀ (by positivity)]
  exact le_csSup b ⟨w,hw,hp,rfl⟩

/-- Tomar's selection masses multiplied by m(2m+3). -/
def weights (m k i : ℕ) : ℝ := (m:ℝ)+1 - if i=k then 1 else 0

theorem weights_sum (hk : k < n) (m : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, weights m k i * f i) = (m+1)*(∑ i ∈ range n, f i)-f k := by
  simp only [weights, sub_mul, sum_sub_distrib, ← mul_sum, ite_mul, one_mul, zero_mul,
    sum_ite_eq',mem_range,hk,↓reduceIte]

theorem weights_mass (hk : k < 2*m+1) : mass (weights m k) (2*m+1) = (m:ℝ)*(2*m+3) := by
  have h := weights_sum hk m (fun _ => 1)
  simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at h
  unfold mass
  push_cast at h
  linarith only [h]

theorem weights_quad (P : Seq X) (hk : k < n) (m : ℕ) :
    quad P n (weights m k) =
      ((m:ℝ)+1)^2*energy P n - 2*(m+1)*row P n (P k) := by
  have e (i : ℕ) :
      (∑ j ∈ range n, weights m k j * dist (P i) (P j)) =
        (m+1)*row P n (P i)-dist (P i) (P k) :=
    weights_sum hk m (fun j => dist (P i) (P j))
  have r : (∑ i ∈ range n, dist (P i) (P k)) = row P n (P k) :=
    sum_congr rfl fun i _ => dist_comm _ _
  unfold quad
  simp_rw [e]
  rw [weights_sum hk m (fun i => (m+1)*row P n (P i)-dist (P i) (P k)),sum_sub_distrib,
    ← mul_sum,r,dist_self]
  unfold energy
  ring

/-- Total length on the complement of the n-cycle for n ≥ 3. -/
def edges (P : Seq X) (n : ℕ) := energy P n/2 - length P n

def target (m : ℕ) : ℝ := ((m:ℝ)-1)*(2*m+3)^2/(4*(m+1))

theorem target_nonneg (hm : 1 ≤ m) : 0 ≤ target m := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold target
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg _)) (by positivity)

private theorem algebra {s e r u : ℝ} (hm : 1 ≤ u)
    (hs : e/2+(u-1)*r ≤ u^2*s)
    (hc : 2*((u+1)^2*e - 2*(u+1)*r) ≤ C*(u*(2*u+3))^2) :
    e/2-s ≤ (u-1)*(2*u+3)^2/(4*(u+1))*C := by
  have hu : 0 < u := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*(u+1) by positivity)]

theorem bound_of_selection (h : Period P (2*m+1)) (hm : 1 ≤ m) (hb : Selects P m)
    (massLaw : MassBound P (2*m+1) C) : edges P (2*m+1) ≤ target m*C := by
  obtain ⟨j,hj⟩ := hb
  let k := j%(2*m+1)
  have hk : k < 2*m+1 := Nat.mod_lt _ (by omega)
  have hw (i : ℕ) : 0 ≤ weights m k i := by unfold weights;split <;> linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have H := massLaw (weights m k) hw (by rw [weights_mass hk]; positivity)
  rw [weights_quad P hk,weights_mass hk,show P k = P j from h.reduce j] at H
  exact algebra hm' hj H

/-- Tomar's Conjecture 10.3, geometric part in every previously open order. -/
theorem geometric_large (hX : CAT0 X) (h : Period P (2*m+1)) (hm : 8 ≤ m) :
    edges P (2*m+1) ≤ target m * content P (2*m+1) :=
  bound_of_selection h (by omega) (selection hX h hm) (content_bound h (by omega))

end TensorFrontier.Polygon
