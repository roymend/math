import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic fibers in binary fields

The map (u,v) ↦ u v (u+v) has 3q-2 preimages above zero and q-2
above any other value when cubing permutes the field. The weighted
form is convenient for counting walks without a Fourier transform.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Expanders.Curve

variable {K : Type} [Field K] [CharP K 2]

theorem two : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2

theorem twice (u : K) : u + u = 0 := by rw [← two_mul,two,zero_mul]

theorem neg (u : K) : -u = u := neg_eq_of_add_eq_zero_left (twice u)

theorem zero_pair {u v : K} : u+v = 0 ↔ u = v := by
  rw [← eq_neg_iff_add_eq_zero,neg]

theorem cross (u v : K) :
    (u+v)^3 = u^3+v^3+u*v*(u+v) := by
  calc
    _ = u^3+v^3+u*v*(u+v)+2*(u*v*(u+v)) := by ring
    _ = _ := by rw [two,zero_mul,add_zero]

theorem cube_shift (a u v : K) :
    (a+u)^3 + (a+v)^3 + (a+u+v)^3 = a^3+u*v*(u+v) := by
  calc
    _ = a^3+u*v*(u+v)+2*((a+u+v)^3 - 3*a*u*v - 2*u*v*(u+v)) := by ring
    _ = _ := by rw [two,zero_mul,add_zero]

theorem card_odd (j : ℕ) : ∃ m : ℕ, 2^(2*j+1) = 3*m + 2 := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨4*m+2,?_⟩
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega,pow_add,h]
    ring

variable [Fintype K]

omit [CharP K 2] in
theorem cube_permutation {m : ℕ} (h : Fintype.card K = 3*m+2) :
    Function.Bijective (fun x : K => x^3) := by
  apply (Finite.injective_iff_bijective).mp
  have p (x : K) : (x^3)^(2*m+1) = x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [← pow_mul,show 3*(2*m+1) = (Fintype.card K - 1)*2 + 1 by omega,
      pow_succ,pow_mul,FiniteField.pow_card_sub_one_eq_one x hx,one_pow,one_mul]
  exact fun x y e => (p x).symm.trans ((congrArg (fun z : K => z^(2*m+1)) e).trans (p y))

omit [CharP K 2] in
private theorem shear (g : K → ℝ) (u : K) :
    (∑ v, g (u*v*(u+v))) = ∑ w, g (u^3*(w*(1+w))) := by
  by_cases hu : u = 0
  · simp [hu]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ u hu) (fun v => g (u*v*(u+v)))]
  exact sum_congr rfl fun w _ => congrArg g (by change u*(u*w)*(u+u*w) = _;ring)

private theorem fiber_sum (hc : Function.Bijective (fun u : K => u^3))
    (g : K → ℝ) (w : K) :
    ∑ u, g (u^3*(w*(1+w))) = (∑ z, g z) +
      (if w = 0 then (Fintype.card K:ℝ)*g 0 - ∑ z, g z else 0) +
      (if w = 1 then (Fintype.card K:ℝ)*g 0 - ∑ z, g z else 0) := by
  by_cases h₀ : w = 0
  · simp [h₀]
  by_cases h₁ : w = 1
  · simp [h₁,twice]
  have a : 1+w ≠ 0 := fun e => h₁ (zero_pair.mp e).symm
  have t := mul_ne_zero h₀ a
  simp only [h₀,h₁,↓reduceIte,add_zero]
  exact ((Equiv.ofBijective _ hc).trans (Equiv.mulRight₀ _ t)).sum_comp g

theorem fibers (hc : Function.Bijective (fun u : K => u^3)) (g : K → ℝ) :
    (∑ u, ∑ v, g (u*v*(u+v))) =
      2*Fintype.card K*g 0 + ((Fintype.card K:ℝ)-2)*∑ z, g z := by
  simp_rw [shear]
  rw [sum_comm]
  simp only [fiber_sum hc,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,↓reduceIte]
  ring

end TensorFrontier.Expanders.Curve
