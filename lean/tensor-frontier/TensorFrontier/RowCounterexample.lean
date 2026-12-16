import TensorFrontier.RowFormula
import TensorFrontier.RowCost

/-!
# The same counterexample satisfies all three upper bounds

Conditions 2, 3 and 4 of Dawar–Pago–Seppelt, Conjecture 7.7, hold
simultaneously for a family that violates condition 1. The symmetric
circuit has quadratic total size. We also give an ordinary formula.
-/
noncomputable section
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {n m : ℕ}


def trivialNet (n m : ℕ) : Network n m Unit where
  root := ()
  times _ := true
  inputs _ := {.inl 1}
  children _ := ∅
  level _ := 0
  earlier := by simp
  rooted := by simp
  val _ := 1
  computes := by simp [readLabel]

theorem symmetric_one (n m : ℕ) : SymmetricLE (symmetricBudget n m) (1 : Rect n m) := by
  refine symmetric_of_size (trivialNet n m) rfl ?_ ?_
  · refine Network.rigid_of_distinct _ (fun _ _ _ _ _ => Subsingleton.elim ..) ?_
    intro π
    exact ⟨1, by simp [Network.Extends,trivialNet,relabel]⟩
  · refine ((trivialNet n m).size_bound 1 (by simp [trivialNet])).trans ?_
    simp only [symmetricBudget,Fintype.card_unit]
    omega

theorem symmetric_half (n m : ℕ) :
    SymmetricLE (symmetricBudget n m) (formal (half n m)) := by
  by_cases he : n=0 ∨ m=0
  · rw [formal_empty _ he]
    exact symmetric_one n m
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  obtain ⟨S,c,hS,e⟩ := interpolate_half n hm
  have hs : S.Nonempty := card_pos.mp (by omega)
  rw [e]
  exact symmetric_of_size (Interp.network n m hs c) rfl
    (Interp.rigid hn hm hs c) (Interp.quadratic hS m c hs)

/-- The polynomials used for the size bounds evaluate to the same
functions used for counting width, on every rational table. -/
theorem all_three :
    ∃ F : ∀ n m, Graph n m,
      (∀ n m, WidthLE 2 (subgraph (F n m))) ∧
      (∀ n m, SymmetricLE (symmetricBudget n m) (formal (F n m))) ∧
      (∀ n m, Model.formula.computes (2+3*budget n m) (formal (F n m))) ∧
      (∀ n m (a : Table n m), eval (Function.uncurry a) (formal (F n m)) = subgraph (F n m) a) ∧
      ¬ ∃ b, ∀ n m, LogicalCoverLE b (F n m) :=
  ⟨half, half_width, symmetric_half, formula_half, fun _ _ => eval_formal _, by
    rintro ⟨b,h⟩
    exact Nat.not_succ_le_self b (half_lower (b+1) (h _ _))⟩

end TensorFrontier.Counting
