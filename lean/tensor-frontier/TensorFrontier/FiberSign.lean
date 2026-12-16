import TensorFrontier.CubeCharacter

/-!
# Projecting a parity mask through a map of label sets
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem walsh_sign (s x : Cube X) : walsh s x = 1 ∨ walsh s x = -1 := by
  have h : (walsh s x)^2 = 1 := by
    rw [walsh, ← prod_pow]
    exact prod_eq_one fun i _ => by unfold factor; split <;> simp [spin_sq]
  exact sq_eq_one_iff.mp h

def fiber (π : X → Y) (t : Cube X) (i : Y) : Cube X :=
  fun j => if π j = i then t j else false

def project (π : X → Y) (t : Cube X) : Cube Y :=
  fun i => decide (walsh (fiber π t i) (fun _ => true) = -1)

omit [Fintype Y] in
theorem project_witness (π : X → Y) (t : Cube X) (i : Y) (hi : project π t i = true) :
    ∃ j, t j = true ∧ π j = i := by
  by_contra! h
  have : fiber π t i = fun _ => false := by
    funext j
    unfold fiber
    split
    · cases b : t j with
      | false => rfl
      | true => exact (h j b (by assumption)).elim
    · rfl
  norm_num [project, this,walsh,factor] at hi

omit [Fintype Y] in
theorem factor_project (π : X → Y) (t : Cube X) (i : Y) (a : Bool) :
    factor (project π t i) a = ∏ j, if π j = i then factor (t j) a else 1 := by
  have id : (∏ j, if π j = i then factor (t j) a else 1) =
      walsh (fiber π t i) (fun _ => a) := by
    refine prod_congr rfl fun j _ => ?_
    by_cases e : π j = i <;> simp [fiber,e,factor]
  rw [id]
  cases a
  · simp [factor,spin,walsh]
  · rcases walsh_sign (fiber π t i) (fun _ => true) with h|h <;>
      norm_num [project,h,factor,spin]

theorem project_char (π : X → Y) (t : Cube X) (x : Cube Y) :
    walsh (project π t) x = walsh t (x ∘ π) := by
  unfold walsh
  simp_rw [factor_project]
  rw [prod_comm]
  exact prod_congr rfl fun j _ => Fintype.prod_ite_eq (π j) (fun i => factor (t j) (x i))

end TensorFrontier.Cubic.Parity.Projection
