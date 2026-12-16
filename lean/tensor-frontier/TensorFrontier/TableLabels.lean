import TensorFrontier.ParityQueries

/-!
# Two decoding rules for squared Walsh coefficients

For a projected mask take one of its active coordinates, with a
default coordinate for the zero mask. For a mask being projected
split the mass evenly over all active coordinates. We may discard
the mass at its zero mask.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X : Type} [Fintype X]

structure Weight (X : Type) [Fintype X] where
  val : X → ℝ
  positive : ∀ x, 0 ≤ val x
  bound : ∑ x, val x ≤ 1

def mixture (a : Table X) (D : Cube X → Weight X) : Weight X where
  val x := ∑ t, coeff a t ^ 2 * (D t).val x
  positive x := sum_nonneg fun t _ => mul_nonneg (sq_nonneg _) ((D t).positive x)
  bound := by
    rw [sum_comm, ← parseval a]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (D t).bound

def spread (t : Cube X) : Weight X where
  val i := if i ∈ active t then 1 / ((active t).card : ℝ) else 0
  positive i := by split <;> positivity
  bound := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    by_cases h : (active t).card = 0
    · simp [h]
    · have pos : (0:ℝ) < (active t).card := by exact_mod_cast Nat.pos_of_ne_zero h
      exact le_of_eq (by field_simp)

variable [Nonempty X]

def pick (s : Cube X) : X :=
  if h : ∃ i, s i = true then h.choose else Classical.arbitrary X

theorem pick_active {s : Cube X} (h : ∃ i, s i = true) : s (pick s) = true := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

def single (s : Cube X) : Weight X where
  val i := if pick s = i then 1 else 0
  positive i := by split <;> norm_num
  bound := by simp

def decoded (a : Table X) := mixture a single

theorem coeff_le (a : Table X) (s : Cube X) :
    coeff a s ^ 2 ≤ (decoded a).val (pick s) := by
  have h := single_le_sum (s := univ)
    (f := fun t => coeff a t ^ 2 * (single t).val (pick s))
    (fun t _ => mul_nonneg (sq_nonneg _) ((single t).positive _)) (mem_univ s)
  simpa only [decoded, mixture,single,ite_true,mul_one] using h

end TensorFrontier.Cubic.Parity.Projection
