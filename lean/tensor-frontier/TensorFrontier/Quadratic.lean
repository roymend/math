/- The Lagrange argument adapts the power interpolation lemma of OpenAI,
openai/math, lean/OAI/Hierarchy/Interpolation.lean, revision
231fff3d84657fd4e36282e32c099d048bbe6b68, licensed under Apache-2.0.
The projection here uses an arbitrary integer statistic. -/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Linear combinations of bounded-degree substitutions -/
noncomputable section
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier

variable {F σ τ : Type} [Field F]

def Quadratic (N : ℕ) (p : MvPolynomial σ F) (g : MvPolynomial τ F) : Prop :=
  ∃ (S : Finset F) (c : F → F) (X : F → σ → MvPolynomial τ F),
    S.card ≤ N ∧ (∀ t i, (X t i).totalDegree ≤ 2) ∧
      g = ∑ t ∈ S, C (c t) * aeval (X t) p

theorem samples [Infinite F] (N t : ℕ) :
    ∃ (S : Finset F) (c : F → F), S.card = N ∧
      ∀ r < N, ∑ u ∈ S, c u * u^r = if r=t then 1 else 0 := by
  obtain ⟨S,hS⟩ := Infinite.exists_subset_card_eq F N
  refine ⟨S,fun u => (Lagrange.basis S id u).coeff t,hS,fun r hr => ?_⟩
  have low : ((Polynomial.X : Polynomial F)^r).degree < S.card := by
    rw [hS,Polynomial.degree_X_pow]
    exact_mod_cast hr
  have interp := Lagrange.eq_interpolate (v := id) (s := S) Function.injective_id.injOn low
  have eq := congrArg (fun p : Polynomial F => p.coeff t) interp
  simp only [Lagrange.interpolate_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow,Polynomial.eval_pow,Polynomial.eval_X,id_eq] at eq
  simpa only [mul_comm,eq_comm] using eq.symm

theorem sample_sum {I : Type} [Fintype I] (S : Finset F) (c : F → F) (N t : ℕ)
    (h : ∀ r < N, ∑ u ∈ S, c u * u^r = if r=t then 1 else 0)
    (f : I → MvPolynomial τ F) (e : I → ℕ) (he : ∀ i, e i < N) :
    (∑ u ∈ S, C (c u) * ∑ i, C (u ^ e i) * f i) =
      ∑ i, if e i = t then f i else 0 := by
  simp only [mul_sum,← mul_assoc,← map_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,← map_sum,h _ (he i)]
  split <;> simp

end TensorFrontier
