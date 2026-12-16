import TensorFrontier.Rank
import OAI.Computability.BorderVNP.Model
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Diagonal submatrices in the border of rank-r arrays

The determinant is an explicit separating polynomial. The coefficient
field can be any field. In the application to border rank we use the
algebraic closure of the original field.
-/
noncomputable section
open Finset MvPolynomial OAI.Computability.BorderVNP
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

variable {V J : Type} [Fintype V] [Fintype J] {Y : V → Type} {F K : Type*}
  [Field F] [Field K] {r : ℕ}

def Border (T : ArrayTensor K Y) (r : ℕ) :=
  T ∈ imageClosure {Z : ArrayTensor K Y | Z.RankLE r}

theorem exact_border {T : ArrayTensor K Y} (h : T.RankLE r) : Border T r :=
  subset_imageClosure _ h

structure TwoSides (f : J → J → (i : V) → Y i) : Prop where
  reads : ∀ i, (∀ x y z, f x y i = f x z i) ∨ (∀ x y z, f x z i = f y z i)

namespace TwoSides

variable {f : J → J → (i : V) → Y i}

def matrix (f : J → J → (i : V) → Y i) (T : ArrayTensor K Y) : Matrix J J K :=
  fun x y => T (f x y)

theorem rank (h : TwoSides f) {T : ArrayTensor K Y} (b : T.RankLE r) :
    (matrix f T).rank ≤ r := by
  obtain ⟨a,ha⟩ := b
  let left (i : V) := ∀ x y z, f x y i = f x z i
  let A : Matrix J (Fin r) K := fun x j => ∏ i, if left i then a j i (f x x i) else 1
  let B : Matrix (Fin r) J K := fun j y => ∏ i, if left i then 1 else a j i (f y y i)
  have eq : matrix f T = A * B := by
    ext x y
    rw [Matrix.mul_apply]
    refine (ha (f x y)).trans ?_
    apply sum_congr rfl
    intro j _
    unfold A B
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases l : left i
    · simp [l,l x y x]
    have right := (h.reads i).resolve_left l
    simp [l,right x y y]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (A.rank_le_card_width.trans (Fintype.card_fin r).le)

variable [DecidableEq J]

def test (f : J → J → (i : V) → Y i) (K : Type*) [Field K] :=
  Matrix.det (Matrix.of (fun x y => X (f x y)) : Matrix J J (MvPolynomial ((i : V) → Y i) K))

omit [Fintype V] in
theorem eval_test (f : J → J → (i : V) → Y i) (T : ArrayTensor K Y) :
    eval T (test f K) = (matrix f T).det := by
  rw [test,RingHom.map_det]
  congr 1
  ext x y
  exact eval_X _

theorem bound (h : TwoSides f) {T : ArrayTensor K Y} (b : Border T r)
    (live : ∀ x y, T (f x y) ≠ 0 ↔ x = y) :
    Fintype.card J ≤ r := by
  have nonzero : (matrix f T).det ≠ 0 := by
    have diag : matrix f T = Matrix.diagonal (fun x => T (f x x)) := by
      ext x y
      rw [Matrix.diagonal_apply]
      by_cases same : x = y
      · subst y;rw [ite_eq_left rfl];rfl
      rw [ite_eq_right same]
      exact not_ne_iff.mp (mt (live x y).mp same)
    rw [diag,Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr (fun x _ => (live x x).mpr rfl)
  by_contra bad
  apply nonzero
  rw [← eval_test]
  apply b
  intro U hU
  rw [eval_test]
  by_contra ne
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne)
  exact bad ((Matrix.rank_of_isUnit _ unit).ge.trans (h.rank hU))

end TwoSides

end TensorFrontier.Cubic
