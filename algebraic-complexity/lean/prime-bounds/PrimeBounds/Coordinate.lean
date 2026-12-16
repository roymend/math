import PrimeBounds.Gradient

/-! # One prescribed coordinate suffices -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [Fintype N] [DecidableEq N]


abbrev Data (N : Type) := (N × N) ⊕ N
abbrev FieldOf (K N : Type) [Field K] := RF K (Data N)
def mat (K N : Type) [Field K] : Matrix N N (FieldOf K N) :=
  Matrix.of fun i j => input K (.inl (i,j))
def rhs (K N : Type) [Field K] (i : N) : FieldOf K N := input K (.inr i)
def Solves (x : N → FieldOf K N) : Prop :=
  ∀ i, ∑ j, mat K N i j * x j = rhs K N i

def jac (x : N → FieldOf K N) : Matrix N N (FieldOf K N) :=
  Matrix.of fun i j => partialD (.inr j) (x i)

variable {x : N → FieldOf K N}

omit [DecidableEq N] in
theorem partial_sum (i : I) (f : N → RF K I) :
    partialD i (∑ j, f j) = ∑ j, partialD i (f j) := by
  simp [partialD,part]

theorem Solves.right (h : Solves x) : mat K N * jac x = 1 := by
  ext i j
  have e := congrArg (partialD (K:=K) (.inr j)) (h i)
  simpa [partial_sum,partial_mul,mat,rhs,Matrix.mul_apply,Matrix.one_apply,jac] using e

theorem Solves.left (h : Solves x) : jac x * mat K N = 1 := mul_eq_one_comm.mp h.right

theorem Solves.row (h : Solves x) (i : N) : ∃ k, jac x i k ≠ 0 := by
  by_contra! hn
  have he := congrArg (fun A => A i i) h.left
  simp [Matrix.mul_apply,hn] at he

theorem Solves.entry (h : Solves x) (i k j : N) :
    partialD (.inl (k,j)) (x i) = -(x j * jac x i k) := by
  let u (l : N) := partialD (.inl (k,j)) (x l)
  have e : (mat K N).mulVec u = Pi.single k (-x j) := by
    funext l
    have hh := congrArg (partialD (K:=K) (.inl (k,j))) (h l)
    simp only [partial_sum,partial_mul,mat,Matrix.of_apply,rhs,partial_input,
      Sum.inl.injEq,Prod.mk.injEq,Sum.inr_ne_inl,ite_false,Finset.sum_add_distrib] at hh
    rw [Pi.single_apply]
    by_cases he : l = k
    · subst l
      simp [ite_mul] at hh
      rw [ite_eq_left rfl]
      exact eq_neg_of_add_eq_zero_left hh
    · simp [he] at hh
      rw [ite_eq_right he]
      exact hh
  have he := congrArg (jac x).mulVec e
  rw [Matrix.mulVec_mulVec,h.left,Matrix.one_mulVec] at he
  change u i = _
  rw [he]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_comm]

/-- From one coordinate to a full solution, charging only nonlinear gates. -/
theorem Solves.full (h : Solves x) {n : ℕ} {T : Set (FieldOf K N)}
    (run : Run (still K (Data N)) (start K (Data N)) n T) (i : N) (hi : x i ∈ T) :
    ∃ (W : Set (FieldOf K N)) (l : ℕ), Run (still K (Data N)) (start K (Data N)) l W ∧
      l ≤ 3*n + Fintype.card N ∧ ∀ j, x j ∈ W := by
  obtain ⟨k,hk⟩ := h.row i
  obtain ⟨U,s,r,hs,hU⟩ := reverse run hi
  obtain ⟨W,w,_,hw⟩ := negativeRatios r (hU (.inr k)) hk
    (fun j => partialD (.inl (k,j)) (x i)) (fun j => hU _) Finset.univ
  refine ⟨_,_,w,by rw [Finset.card_univ]; omega,?_⟩
  intro j
  have m := hw j (Finset.mem_univ j)
  change -(partialD (.inl (k,j)) (x i) / jac x i k) ∈ W at m
  simpa only [h.entry,neg_div,neg_neg,mul_div_cancel_right₀ _ hk] using m

end Solve
end Circuit
end PrimeBounds
