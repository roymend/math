import TensorFrontier.WireBlocks

/-!
# Signed masses for arbitrary atom populations

For a block of relative size p among d blocks, put w = 2p − 1/d.
Then w ≤ d p² by a square. A signed measure of mass one still obeys
the exact two-value variance identity, even if some w are negative.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Robust

namespace Placement
variable {A D H : Type} [Fintype A] [Fintype D] [DecidableEq D]
  {c : ℕ} {a : ℝ}

variable [Nonempty A] [Nonempty D]

def mass (b : A → D) (u : D) : ℝ :=
  2 * countAt b u / Fintype.card A - 1 / Fintype.card D

theorem total_mass (b : A → D) : ∑ u, mass b u = 1 := by
  have e : ∑ u, (countAt b u:ℝ) = Fintype.card A := by
    simpa [countAt] using sum_fiberwise univ b (fun _ => (1:ℝ))
  have bpos : (0:ℝ) < Fintype.card A := by positivity
  have dpos : (0:ℝ) < Fintype.card D := by positivity
  unfold mass
  rw [sum_sub_distrib,← sum_div,← mul_sum,e,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

def Small (b : A → D) := ∀ u, 4 * countAt b u ≤ Fintype.card A

omit [Nonempty D] in
theorem cap_mass {b : A → D} (small : Small b) (u : D) : mass b u ≤ 1/2 := by
  have bpos : (0:ℝ) < Fintype.card A := by positivity
  have four : 4 * (countAt b u:ℝ) ≤ Fintype.card A := by exact_mod_cast small u
  apply (sub_le_self _ (by positivity : (0:ℝ) ≤ 1 / Fintype.card D)).trans
  rw [div_le_iff₀ bpos]
  linarith

theorem mass_sq (b : A → D) (u : D) :
    (Fintype.card A:ℝ)^2 / Fintype.card D * mass b u ≤ (countAt b u:ℝ)^2 := by
  have bpos : (0:ℝ) < Fintype.card A := by positivity
  have dpos : (0:ℝ) < Fintype.card D := by positivity
  unfold mass
  field_simp
  nlinarith [sq_nonneg ((Fintype.card A:ℝ) - Fintype.card D * countAt b u)]

omit [DecidableEq D] [Nonempty D] in
theorem indicator_variance (w : D → ℝ) (total : ∑ u, w u = 1)
    (χ : D → Fin 3) (j : Fin 3) (B M m : ℝ) (e : ∑ u with χ u = j, w u = m) :
    B^2*m*(1-m) ≤ ∑ u, w u*(B*bit j (χ u) - M)^2 := by
  have id (u : D) : w u * (B*bit j (χ u)-M)^2 =
      w u * M^2 + (if χ u = j then w u else 0)*(B^2-2*B*M) := by
    by_cases yes : χ u = j
    · simp only [bit,yes,ite_true];ring
    simp [bit,yes,Ne.symm yes]
  simp_rw [id]
  rw [sum_add_distrib,← sum_mul,← sum_mul,total,← sum_filter,e]
  nlinarith [sq_nonneg (M-B*m)]

def scale (_b : A → D) (c : ℕ) (a : ℝ) :=
  2*c*a*(Fintype.card A:ℝ)^2 / Real.sqrt (Fintype.card D)

variable [DecidableEq A]

theorem load (h : 2*a^2 < 1) (b : A → D) (χ : D → Fin 3) (j : Fin 3) (m : ℝ)
    (e : ∑ u with χ u = j, mass b u = m) :
    (scale b c a)^2*m*(1-m) ≤
      ‖gather (fun i => χ (b (tail i))) (sites h b c) j‖^2 := by
  let B : ℝ := Fintype.card A
  let d : ℝ := Fintype.card D
  let M : ℝ := countAt (χ ∘ b) j
  let r : ℝ := 2*c*a
  have f : (scale b c a)^2*m*(1-m) = (r^2*(B^2/d))*(B^2*m*(1-m)) := by
    unfold scale B d r
    rw [div_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [f]
  apply le_trans _ (ordinary _)
  apply le_trans (mul_le_mul_of_nonneg_left
    (indicator_variance _ (total_mass b) χ j B M m e) (by unfold d;positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [balance]
  have ineq := mul_le_mul_of_nonneg_left (mass_sq b u) (sq_nonneg r)
  convert mul_le_mul_of_nonneg_right ineq (sq_nonneg (B*bit j (χ u)-M)) using 1 <;>
    simp only [r,B,d,M] <;> ring

end Placement

end TensorFrontier.Robust
