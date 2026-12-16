import TensorFrontier.Quadratic
import TensorFrontier.Tallies
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Simultaneous interpolation of type counts

For r types and n positions the grid has (n+1)^r points. Each
evaluation factors as a product over positions.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover

open MvPolynomial
variable {T X F σ : Type} [Fintype T] [Fintype X] [Field F]

abbrev Grid (T : Type) (n : ℕ) := T → Fin (n+1)

theorem delta [Infinite F] (n r : ℕ) :
    ∃ x a : Fin (n+1) → F, ∀ i ≤ n, ∑ j, a j * x j^i = if i = r then 1 else 0 := by
  obtain ⟨S,c,s,h⟩ := samples (F := F) (n+1) r
  let u : Fin (n+1) ≃ S := Fintype.equivOfCardEq (by simp [s])
  refine ⟨fun j => (u j).val,fun j => c (u j).val,fun i hi => ?_⟩
  rw [← h i (Nat.lt_succ_of_le hi),← S.sum_coe_sort]
  exact Fintype.sum_equiv u _ _ fun _ => rfl

theorem many_delta [Infinite F] (n : ℕ) (d : T → ℕ) :
    ∃ (y : Grid T n → T → F) (a : Grid T n → F), ∀ e : T → ℕ, (∀ i, e i ≤ n) →
      (∑ u, a u * ∏ i, y u i ^ e i) = if e = d then 1 else 0 := by
  choose x c h using fun i => delta (F := F) n (d i)
  refine ⟨fun u i => x i (u i),fun u => ∏ i, c i (u i),fun e he => ?_⟩
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (f := fun i j => c i j * x i j ^ e i)]
  simp_rw [fun i => h i (e i) (he i)]
  split
  next v => subst e;simp
  next v =>
    obtain ⟨i,u⟩ := Function.ne_iff.mp v
    exact prod_eq_zero (mem_univ i) (ite_eq_right u)

def layer (W : X → T → MvPolynomial σ F) (y : T → F) :=
  ∏ j, ∑ i, W j i * C (y i)

theorem layer_eq (W : X → T → MvPolynomial σ F) (y : T → F) :
    layer W y = ∑ f : X → T, (∏ j, W j (f j)) * C (∏ i, y i ^ tally f i) := by
  rw [layer,Fintype.prod_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_mul_distrib,← map_prod,prod_tally f y]

theorem interpolate [Infinite F] (W : X → T → MvPolynomial σ F) (d : T → ℕ) :
    ∃ (y : Grid T (Fintype.card X) → T → F) (a : Grid T (Fintype.card X) → F),
      (∑ f : X → T, if tally f = d then ∏ j, W j (f j) else 0) =
        ∑ u, layer W (y u) * C (a u) := by
  obtain ⟨y,a,h⟩ := many_delta (F := F) (Fintype.card X) d
  refine ⟨y,a,?_⟩
  simp only [layer_eq,sum_mul,mul_assoc,← map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [← mul_sum,← map_sum]
  simp_rw [mul_comm (a := ∏ i, y _ i ^ tally f i),h (tally f) (tally_le f)]
  split <;> simp

end TensorFrontier.Hom.Inj.Cover
