import PrimeBounds.Pairing

/-! # Testing the ordered polar identity on coordinate vectors -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

open Twist
namespace Squared
variable {A M : Type} [Fintype A] [Fintype M]


abbrev Vars (A : Type) := Fin 3 × A

def form (T : Three A → F) (v : Vars A → F) : F :=
  ∑ i, ∑ j, ∑ k, T (i,j,k) * (v (0,i)^2 * v (1,j) * v (2,k))

def vector (F : Type) [Field F] (a : Fin 3) (i : A) : Vars A → F := Pi.single (a,i) 1

def XOnly (x : Vars A → F) : Prop := ∀ i, x (1,i) = 0 ∧ x (2,i) = 0

omit [Fintype A] in
theorem only_vector (i : A) : XOnly (vector F 0 i) := by
  intro j
  norm_num [vector,Pi.single_apply]

omit [Fintype A] in
theorem XOnly.add {x y : Vars A → F} (hx : XOnly x) (hy : XOnly y) : XOnly (x+y) := by
  intro j
  simp [(hx j).1,(hx j).2,(hy j).1,(hy j).2]

omit [Fintype A] in
theorem XOnly.scale {x : Vars A → F} (a : F) (hx : XOnly x) : XOnly (a • x) := by
  intro j
  simp [(hx j).1,(hx j).2]

theorem cut_form (T : Three A → F) {x : Vars A → F} (hx : XOnly x) (j k : A) :
    cut (form T) x (vector F 1 j) (vector F 2 k) = ∑ i, T (i,j,k) * x (0,i)^2 := by
  have h1 (i) := (hx i).1
  have h2 (i) := (hx i).2
  norm_num [cut,form,vector,Pi.single_apply,h1,h2,ite_mul,mul_ite]

theorem extract_form (T : Three A → F) {x : Vars A → F} (hx : XOnly x) (j k : A)
    {r : F} (hr : r^2 - r ≠ 0) :
    extract r (form T) x (vector F 1 j) (vector F 2 k) = ∑ i, T (i,j,k) * x (0,i)^2 := by
  rw [extract,cut_form T (hx.scale r),cut_form T hx,div_eq_iff hr,Finset.mul_sum,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem test (T : Three A → F) (i j k : A) {r : F} (hr : r^2 - r ≠ 0) :
    extract r (form T) (vector F 0 i) (vector F 1 j) (vector F 2 k) = T (i,j,k) := by
  rw [extract_form T (only_vector _) j k hr]
  simp [vector,Pi.single_apply,ite_pow,mul_ite]

theorem test_add [CharP F 2] (T : Three A → F) (i w j k : A) {r : F} (hr : r^2 - r ≠ 0) :
    extract r (form T) (vector F 0 i + vector F 0 w) (vector F 1 j) (vector F 2 k) =
      extract r (form T) (vector F 0 i) (vector F 1 j) (vector F 2 k) +
      extract r (form T) (vector F 0 w) (vector F 1 j) (vector F 2 k) := by
  rw [extract_form T ((only_vector _).add (only_vector _)) j k hr,
    extract_form T (only_vector _) j k hr,extract_form T (only_vector _) j k hr]
  simp only [Pi.add_apply,CharTwo.add_sq,mul_add,Finset.sum_add_distrib]

theorem quartic_bound [CharP F 2] (fl : Flats F) [Nonempty M]
    {B : Type} [Fintype B] [Nonempty B] (Q : Quartic F (Vars (M × M) → F) B)
    (e : ∀ v, form cycle v = Q.eval v) {r : F} (hr : r^2 - r ≠ 0) :
    exponent * fee M ≤ fee (B × Bool) + 28 := by
  let u := vector F (A:=M × M)
  have h (i w j k : M × M) : extract r Q.eval (u 0 i + u 0 w) (u 1 j) (u 2 k) =
      extract r Q.eval (u 0 i) (u 1 j) (u 2 k) + extract r Q.eval (u 0 w) (u 1 j) (u 2 k) := by
    rw [← funext e]
    exact test_add cycle i w j k hr
  apply polar_log fl (Q.lists (u 0) (u 1) (u 2)) (Q.polarLabels _ _ _ hr h) (Q.labels _ _ _)
  funext a
  obtain ⟨i,j,k⟩ := a
  exact (test cycle i j k hr).symm.trans (by rw [funext e]; exact Q.eval_eq hr (u 0 i) (u 1 j) (u 2 k))

theorem trace_eq (v : Vars (M × M) → F) :
    form cycle v = ∑ i, ∑ j, ∑ k, v (0,i,j)^2 * v (1,j,k) * v (2,k,i) := by
  simp [form,cycle,Fintype.sum_prod_type,ind,ite_mul,mul_ite]

end Squared
end Circuit
end PrimeBounds
