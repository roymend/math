import TensorFrontier.Jacobian

/-! # Independent power sums of arbitrary distinct positive orders -/
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {K : Type} [Field K] [CharZero K] {I : Type} [Fintype I]

def moment {R : Type} [CommRing R] (x : I → R) (m : ℕ) : R :=
  ∑ j, x j ^ m

def powers (K : Type) [Field K] (a : I → ℕ) (j : I) : MvPolynomial I K :=
  moment (fun i => X i) (a j)

omit [CharZero K] in
theorem power_partial (a : I → ℕ) (j i : I) :
    pderiv i (powers K a j) = (a j : MvPolynomial I K) * (X i)^(a j-1) := by
  simp only [powers, moment, map_sum,pderiv_pow,pderiv_X,Pi.single_apply,mul_ite,mul_one,
    mul_zero]
  simp

private theorem vandermonde_test {r : ℕ} (a : Fin r → ℕ)
    (hp : ∀ j, 0 < a j) (hi : Function.Injective a) :
    (Matrix.of fun i j => pderiv i (powers K a j)).det ≠ 0 := by
  let B := Matrix.of fun i j => pderiv i (powers K a j)
  let f := eval (fun i : Fin r => (2:K)^i.val)
  let v (j : Fin r) := (2:K)^(a j-1)
  have hv : Function.Injective v := by
    intro i j h
    have e : (2:ℕ)^(a i-1) = 2^(a j-1) := by
      dsimp [v] at h
      exact_mod_cast h
    have := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective e
    exact hi (by have := hp i; have := hp j; omega)
  have ht : f.mapMatrix B = (Matrix.vandermonde v).transpose *
      Matrix.diagonal (fun j => (a j : K)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,B,Matrix.of_apply,power_partial,
      Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
    simp only [f, map_mul,map_natCast,map_pow,eval_X,v,← pow_mul]
    rw [Nat.mul_comm i.val, mul_comm]
  change B.det ≠ 0
  intro h
  have hz := congrArg f h
  rw [map_zero, f.map_det,ht, Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal] at hz
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
    (prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (hp j).ne') hz

theorem independent_fin (K : Type) [Field K] [CharZero K] {r : ℕ} (a : Fin r → ℕ)
    (hp : ∀ j, 0 < a j) (hi : Function.Injective a) :
    AlgebraicIndependent K (powers K a) := by
  refine independent (powers K a) ?_ (vandermonde_test (K := K) a hp hi)
  intro j
  simp only [powers,moment,map_sum,map_pow,eval_X,zero_pow (hp j).ne',sum_const_zero]

theorem independent_powers (K : Type) [Field K] [CharZero K] (a : I → ℕ)
    (hp : ∀ j, 0 < a j) (hi : Function.Injective a) :
    AlgebraicIndependent K (powers K a) := by
  let e := Fintype.equivFin I
  let f := rename (R := K) e
  apply AlgebraicIndependent.of_comp f
  have h := (independent_fin K (a ∘ e.symm) (fun i => hp _) (hi.comp e.symm.injective)).comp
    e e.injective
  have eq : f ∘ powers K a = powers K (a ∘ e.symm) ∘ e := by
    funext j
    simp only [Function.comp_apply,f,powers,moment,map_sum,map_pow,rename_X,e.symm_apply_apply]
    exact e.sum_comp (fun i => (X i : MvPolynomial (Fin (Fintype.card I)) K) ^ (a j))
  exact eq.symm ▸ h

theorem independent_values {L : Type} [Field L] [Algebra K L] {x : I → L}
    (hx : AlgebraicIndependent K x) (a : I → ℕ) (hp : ∀ j, 0 < a j)
    (hi : Function.Injective a) :
    AlgebraicIndependent K (fun j => moment x (a j)) := by
  simpa only [powers,moment,map_sum,map_pow,aeval_X] using
    hx.aeval_of_algebraicIndependent (independent_powers K a hp hi)

end TensorFrontier.Moments
