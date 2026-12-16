import TensorFrontier.RowInterpolation
import TensorFrontier.Simulate

/-!
# A formula with size bounded by an explicit cubic polynomial

Every occurrence of a row is costed separately, including across
interpolation samples.
-/
noncomputable section
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {n m : ℕ}


def budget (n m : ℕ) := (n+1)*(n*(m*2+3)+2)

theorem build_factor (i : Fin n) (m : ℕ) (t : ℚ) :
    Build .formula ∅ (m*2+2) (factor i m t) := by
  have h : Build .formula ∅ (m*2) (row i m) := by
    unfold row
    simpa only [card_univ, Fintype.card_fin] using!
      Build.product (m := .formula) (A := ∅) (F := ℚ) (by decide) univ
        (fun j : Fin m => X (i,j)) (fun _ _ => Build.input _)
  simpa only [zero_add] using! (Build.unit _).add (h.scale t)

theorem build_layer (n m : ℕ) (t : ℚ) :
    Build .formula ∅ (n*(m*2+3)) (layer n m t) := by
  simpa only [card_univ, Fintype.card_fin] using!
    Build.product (by decide) univ (fun i : Fin n => factor i m t)
      (fun i _ => build_factor i m t)

theorem build_half (n m : ℕ) :
    Build .formula ∅ (budget n m) (formal (half n m)) := by
  by_cases hm : 0 < m
  · obtain ⟨S,c,hS,eq⟩ := interpolate_half n hm
    rw [eq]
    simpa only [hS] using! Build.sum S (fun t => layer n m t * C (c t))
      (fun t _ => (build_layer n m t).scale (c t))
  · rw [formal_empty _ (Or.inr (by omega))]
    exact (Build.unit _).relax (Nat.zero_le _)

theorem formula_half (n m : ℕ) :
    Model.formula.computes (2+3*budget n m) (formal (half n m)) :=
  Model.realize (build_half n m)

end TensorFrontier.Counting
