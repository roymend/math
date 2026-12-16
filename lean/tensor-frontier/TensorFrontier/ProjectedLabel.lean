import TensorFrontier.QueryBias
import TensorFrontier.TableLabels

/-!
# Charging a negative term to a consistent pair of labels
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X Y : Type} [Fintype X] [Fintype Y]

def matchValue (π : X → Y) (r : Weight X) (l : Weight Y) :=
  ∑ j, r.val j * l.val (π j)

theorem value_nonneg (π : X → Y) (r : Weight X) (l : Weight Y) :
    0 ≤ matchValue π r l :=
  sum_nonneg fun j _ => mul_nonneg (r.positive j) (l.positive _)

theorem projected_set (π : X → Y) (t : Cube X) (neg : walsh t (fun _ => true) = -1) :
    ∃ i, project π t i = true := by
  by_contra! h
  have eq : project π t = fun _ => false := by
    funext i
    exact Bool.eq_false_iff.mpr (h i)
  have hx := project_char π t (fun _ => true)
  rw [eq,show (fun _ : Y => true) ∘ π = fun _ => true from rfl,neg] at hx
  norm_num [walsh,factor] at hx

variable [Nonempty Y]

theorem price (π : X → Y) (t : Cube X) (a : Table Y)
    (neg : walsh t (fun _ => true) = -1) :
    coeff a (project π t) ^ 2 * damp ^ (active t).card ≤
      500 * matchValue π (spread t) (decoded a) := by
  obtain ⟨j,hj,he⟩ := project_witness π t _ (pick_active (projected_set π t neg))
  have hj' : j ∈ active t := by simp [active,hj]
  have hp : (0:ℝ) < (active t).card := by exact_mod_cast card_pos.mpr ⟨j,hj'⟩
  have h : (spread t).val j * (decoded a).val (π j) ≤
      matchValue π (spread t) (decoded a) :=
    single_le_sum (f := fun k => (spread t).val k * (decoded a).val (π k))
      (fun k _ => mul_nonneg ((spread t).positive _) ((decoded a).positive _)) (mem_univ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  have e : (spread t).val j = 1 / ((active t).card:ℝ) := by simp [spread,hj']
  rw [he,e]
  have d : damp ^ (active t).card ≤ 500 / ((active t).card:ℝ) := by
    rw [le_div_iff₀ hp,mul_comm]
    exact damp_bound _
  exact le_trans (mul_le_mul (coeff_le _ _) d (by unfold damp; positivity)
    ((decoded a).positive _)) (le_of_eq (by ring))

theorem charged (π : X → Y) (a : Table Y) (b : Table X) (t : Cube X) :
    -contribution π a b t ≤ 500 * (coeff b t ^ 2 * matchValue π (spread t) (decoded a)) := by
  unfold contribution
  rcases walsh_sign t (fun _ => true) with h|h
  · rw [h]
    have z := value_nonneg π (spread t) (decoded a)
    unfold damp
    exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · rw [h]
    linarith only [mul_le_mul_of_nonneg_left (price π t a h) (sq_nonneg (coeff b t))]

end TensorFrontier.Cubic.Parity.Projection
