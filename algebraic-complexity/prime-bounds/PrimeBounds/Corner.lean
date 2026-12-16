import PrimeBounds.Frame

/-! # A kernel vector supported on a rectangular corner -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [Fintype N] [DecidableEq N]

namespace Flag


variable {J : Type} (w : J → N → N → F)

def test (D : Mat F N) (j : J) : Ext F N :=
  ∑ i, ∑ k, D i k * val F _ (w j i k)

def Good (m : Matrix N N F) (A : Mat F N) := ∀ j, test w (drive m A) j = 0

variable {m : Matrix N N F} {A : Mat F N}

theorem good_shift (h : Good w m A) (S : Mat F N) : Good w m (shift S A) := by
  intro j
  rw [← dm_drive]
  have e := congrArg (der S) (h j)
  simpa only [test,der_sum,der_mul,der_const,der_zero,mul_zero,zero_add,dm_apply] using e

theorem good_smul (h : Good w m A) (a : Ext F N) : Good w m (a • A) := by
  intro j
  unfold drive
  rw [Matrix.mul_smul,Matrix.smul_mul]
  have e : test w (a • drive m A) j = a * test w (drive m A) j := by
    simp [test,Finset.mul_sum,mul_assoc]
  exact e.trans (by rw [h j,mul_zero])

def corner (B C : Finset N) (a : ↥B × ↥C → Ext F N) : Mat F N :=
  Matrix.of fun i j => if hi : i ∈ B then
    if hj : j ∈ C then a (⟨i,hi⟩,⟨j,hj⟩) else 0 else 0

def equations (m : Matrix N N F) (A : Mat F N) : J → Ext F N := test w (drive m A)

theorem equations_linear (m : Matrix N N F) (B C : Finset N) :
    IsLinearMap (Ext F N) (fun a => equations w m (corner B C a)) := by
  constructor
  · intro x y
    have e : corner B C (x+y) = corner B C x + corner B C y := by
      ext i j
      simp only [corner,Matrix.of_apply,Matrix.add_apply]
      split_ifs <;> simp
    simp only [e,equations,drive,mul_add,add_mul]
    funext i
    simp [test,add_mul,Finset.sum_add_distrib]
  · intro a x
    have e : corner B C (a • x) = a • corner B C x := by
      ext i j
      simp only [corner,Matrix.of_apply,Matrix.smul_apply]
      split_ifs <;> simp
    simp only [e,equations,drive,Matrix.mul_smul,Matrix.smul_mul]
    funext i
    simp [test,mul_assoc,Finset.mul_sum]

theorem nonzero_corner [Fintype J] (m : Matrix N N F) (B C : Finset N)
    (h : Fintype.card J < B.card * C.card) :
    ∃ (A : Mat F N) (i : N) (j : N), i ∈ B ∧ j ∈ C ∧ A i j ≠ 0 ∧ Good w m A ∧
      (∀ r ∉ B, ∀ s, A r s = 0) ∧ (∀ s ∉ C, ∀ r, A r s = 0) := by
  let L := (equations_linear w m B C).mk' _
  have hk : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_coe])
  obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp ne
  refine ⟨corner B C a,i,j,i.property,j.property,?_,?_,?_,?_⟩
  · simpa [corner,i.property,j.property] using hij
  · exact fun k => congrFun (LinearMap.mem_ker.mp ha) k
  · intro r hr s
    simp [corner,hr]
  · intro s hs r
    simp [corner,hs]

end Flag
end Solve
end Circuit
end PrimeBounds
