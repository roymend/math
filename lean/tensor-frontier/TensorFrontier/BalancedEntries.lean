import TensorFrontier.ActiveContrast

/-!
# Four signed contributions per table entry

Each entry contributes at its own cell and at the reference corner
with positive sign. It contributes at the two other corners with
negative sign. Taking a linear term against any Boolean matrix
then reads exactly one mixed difference.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial
variable {X Y σ F : Type} [Fintype X] [Fintype Y] [Field F]
  {M : X → Y → Bool} {k q : ℕ} (A : Side M k q) (B : Side (Function.swap M) k q)
  (o : Fin k) (T : Table k q σ F)

def tint (z : X × Y) := (A.color o z.1,B.color o z.2)

def pulse (x : X) (y : Y) (z : X × Y) (t : MvPolynomial σ F) :=
  if z = (x,y) then t else 0

def corners (i j : Fin k) (u v : Fin q) (z : X × Y) (t : MvPolynomial σ F) :=
  pulse (A.pos i u) (B.pos j v) z t - pulse (A.pos i u) (B.ref j) z t -
    (pulse (A.ref i) (B.pos j v) z t - pulse (A.ref i) (B.ref j) z t)

def response (i j : Fin k) (z : X × Y) :=
  ∑ u : Fin q, ∑ v : Fin q, corners A B i j u v z (T (i,u) (j,v))

def balanced (z : X × Y) := response A B T (tint A B o z).1 (tint A B o z).2 z

theorem slice (i j) (z : X × Y) :
    (if tint A B o z = (i,j) then balanced A B o T z else 0) = response A B T i j z := by
  by_cases e : tint A B o z = (i,j)
  · simp [e,balanced]
  rw [ite_eq_right e,eq_comm]
  have miss (x y) (hx : A.color o x = i) (hy : B.color o y = j) (t : MvPolynomial σ F) :
      pulse x y z t = 0 :=
    ite_eq_right (fun h => e (by rw [h,tint];simp [hx,hy]))
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  rw [corners,miss _ _ (A.pos_color ..) (B.pos_color ..),
    miss _ _ (A.pos_color ..) (B.ref_color ..),miss _ _ (A.ref_color ..) (B.pos_color ..),
    miss _ _ (A.ref_color ..) (B.ref_color ..)]
  simp

variable (N : X → Y → Bool)

omit [Fintype X] [Fintype Y] in
theorem bit_mul (b : Bool) (t : MvPolynomial σ F) :
    (bit b : MvPolynomial σ F) * t = if b then t else 0 := by
  cases b <;> simp [bit]

theorem single_cell (x : X) (y : Y) (t : MvPolynomial σ F) :
    (∑ z : X × Y, (bit (N z.1 z.2) : MvPolynomial σ F) * pulse x y z t) =
      (bit (N x y) : MvPolynomial σ F) * t := by
  simp only [pulse,mul_ite,mul_zero]
  rw [sum_ite_eq']
  simp

theorem paired (i j : Fin k) :
    (∑ z : X × Y, if tint A B o z = (i,j) then
        if N z.1 z.2 then balanced A B o T z else 0 else 0) = difference A B N T i j := by
  have e (z : X × Y) :
      (if tint A B o z = (i,j) then
        if N z.1 z.2 then balanced A B o T z else 0 else 0) =
      (bit (N z.1 z.2) : MvPolynomial σ F) * response A B T i j z := by
    rw [← slice A B o,bit_mul]
    split_ifs <;> rfl
  simp only [e,response,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [corners,mul_sub,sum_sub_distrib,single_cell,mixed,Int.cast_sub,sub_mul]

end TensorFrontier.Hom.Inj.Saturated
