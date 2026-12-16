import PrimeBounds.Compression
import PrimeBounds.LinearJet

/-!
# The mixed inverse recurrence

The equations come by applying the product rule to the identity
between the system matrix times the query Jacobian and the identity matrix.
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [Fintype N] [DecidableEq N]

open Solve.Flag

abbrev Over (K N : Type) [Field K] := Ext (FieldOf K N) N
abbrev Block (K N : Type) [Field K] := Mat (FieldOf K N) N
abbrev up (K N : Type) [Field K] := val (FieldOf K N) (N × N)

variable {J : Type} [LinearOrder J]
local notation "M" => mat K N
local notation "g" => frame (FieldOf K N) N

def perturb (A : Block K N) : Data N → Over K N
  | .inl (i,j) => drive M A i j
  | .inr _ => 0

variable (A : J → Block K N)

def jm (s : Finset J) (B : Matrix N N (FieldOf K N)) : Block K N :=
  B.map (jet (up K N) (perturb ∘ A) s)

theorem jm_apply (s : Finset J) (B : Matrix N N (FieldOf K N)) (i j : N) :
    jm A s B i j = jet (up K N) (perturb ∘ A) s (B i j) := rfl

theorem jm_empty (B : Matrix N N (FieldOf K N)) : jm A ∅ B = lift B := by
  ext i j
  rw [jm_apply,jet_empty]
  rfl

theorem jm_one {s : Finset J} (hs : s.Nonempty) : jm A s 1 = 0 := by
  ext i j
  rw [jm_apply,Matrix.one_apply]
  split <;> simp [jet_still _ _ hs one_still]

theorem jm_prod (s : Finset J) (B : Matrix N N (FieldOf K N)) :
    jm A s (M * B) = lift M * jm A s B +
      ∑ a ∈ s, drive M (A a) * jm A (s.erase a) B := by
  ext i j
  rw [jm_apply,Matrix.mul_apply,jet_sum]
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,jm_apply,
    mat,Matrix.of_apply,jet_times,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=s)]
  rfl

theorem lift_mul (B C : Matrix N N (FieldOf K N)) : lift (B*C) = lift B * lift C := by
  exact map_mul _ _ _

theorem lift_one : lift (1 : Matrix N N (FieldOf K N)) = 1 := map_one _

variable {x : N → FieldOf K N}

theorem lifted_inverse (h : Solves x) : lift (jac x) * lift M = 1 := by
  rw [← lift_mul,h.left,lift_one]

def core (x : N → FieldOf K N) (s : Finset J) := g⁻¹ * jm A s (jac x) * (lift M * g)

theorem core_empty (h : Solves x) : core A x ∅ = 1 := by
  rw [core,jm_empty,← mul_assoc, mul_assoc g⁻¹ _ (lift M),lifted_inverse h,mul_one,inv_frame]

theorem core_step (h : Solves x) {s : Finset J} (hs : s.Nonempty) :
    core A x s = -(∑ a ∈ s, A a * core A x (s.erase a)) := by
  have he (B : Block K N) : g⁻¹ * lift (jac x) * drive M B = B * g⁻¹ := by
    rw [drive,← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc g⁻¹ _ (lift M),
      lifted_inverse h,mul_one,inv_frame,one_mul]
  have hz := jm_prod A s (jac x)
  rw [h.right,jm_one A hs] at hz
  have hx := congrArg (fun D => (g⁻¹ * lift (jac x)) * D * (lift M * g)) hz.symm
  simp only [mul_zero,zero_mul,mul_add,add_mul,Matrix.mul_sum,Matrix.sum_mul] at hx
  simp only [← mul_assoc,he] at hx
  rw [mul_assoc g⁻¹ _ (lift M),lifted_inverse h,mul_one] at hx
  apply eq_neg_of_add_eq_zero_left
  simpa only [core,mul_assoc] using hx

end Solve
end Circuit
end PrimeBounds
