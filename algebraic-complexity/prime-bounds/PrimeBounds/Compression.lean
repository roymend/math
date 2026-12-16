import PrimeBounds.Corner

/-!
# Exact lifting on a common subquotient

Two frame derivatives of a single nonzero kernel vector in the corner
produce any matrix unit on the visible block. All tests use the same
generic frame, even for different families of equations.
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

namespace Flag


theorem single_left (p i r s : N) (A : Mat F N) :
    ((Matrix.single p i 1 : Mat F N) * A) r s = if p = r then A i s else 0 := by
  by_cases h : p = r
  · subst r; simp [Matrix.single_mul_apply_same]
  · simp [Matrix.mul_apply,h]

theorem single_right (j q r s : N) (A : Mat F N) :
    (A * (Matrix.single j q 1 : Mat F N)) r s = if q = s then A r j else 0 := by
  by_cases h : q = s
  · subst s; simp [Matrix.mul_single_apply_same]
  · simp [Matrix.mul_apply,h]

theorem shift_apply (A : Mat F N) (p i r s : N) :
    shift (Matrix.single p i 1) A r s =
    der (Matrix.single p i 1) (A r s) +
    (if p = r then A i s else 0) - (if i = s then A r p else 0) := by
  simp only [shift,Matrix.sub_apply,Matrix.add_apply,dm_apply,single_left,single_right]

theorem compress {J : Type} [Fintype J] (w : J → N → N → F)
    (m : Matrix N N F) (B C : Finset N) (h : Fintype.card J < B.card * C.card)
    (p q : N) (hp : p ∉ C) :
    ∃ D : Mat F N, Good w m D ∧ ∀ r ∉ B, ∀ s ∉ C,
      D r s = if r = p ∧ s = q then 1 else 0 := by
  obtain ⟨A,i,j,_,_,hn,ha,hr,hs⟩ := nonzero_corner w m B C h
  let S : Mat F N := Matrix.single p i 1
  let T : Mat F N := Matrix.single j q 1
  have row (r : N) (hr' : r ∉ B) : shift S A r j = if p = r then A i j else 0 := by
    simp [S,shift_apply,hr r hr']
  have col (s : N) (hs' : s ∉ C) (r : N) : shift S A r s = 0 := by
    simp [S,shift_apply,hs s hs',hs p hp]
  refine ⟨(-A i j)⁻¹ • shift T (shift S A),good_smul w (good_shift w (good_shift w ha S) T) _,?_⟩
  intro r hr' s hs'
  rw [Matrix.smul_apply,smul_eq_mul,show T = Matrix.single j q 1 from rfl,
    shift_apply,col s hs',col s hs',row r hr',der_zero]
  simp only [show (r = p) = (p = r) from propext eq_comm,show (s = q) = (q = s) from propext eq_comm]
  by_cases e : p = r <;> by_cases f : q = s <;> simp [e,f,hn]

end Flag
end Solve
end Circuit
end PrimeBounds
