import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor rank and the worst-format exponent

We work with coefficient arrays, with a separate index type at each
party. The arrays used in the exponents below have finite index types.
An s-th Kronecker power groups all s copies of each party together.
The submultiplicative limit is expressed as an infimum (Fekete's lemma).
-/
noncomputable section
open Finset

namespace TensorFrontier

abbrev ArrayTensor (F : Type*) {V : Type} (X : V → Type) := ((i : V) → X i) → F

namespace ArrayTensor
variable {F : Type*} [Field F] {V : Type} [Fintype V] {X : V → Type}

/-- A CP decomposition with r terms. Unused terms may have zero factors. -/
def RankLE (T : ArrayTensor F X) (r : ℕ) : Prop :=
  ∃ a : Fin r → (i : V) → X i → F, ∀ x, T x = ∑ j, ∏ i, a j i (x i)

def power (T : ArrayTensor F X) (s : ℕ) : ArrayTensor F (fun i => Fin s → X i) :=
  fun x => ∏ j, T (fun i => x i j)

/-- Logarithm to base b of asymptotic rank for a nonzero tensor, b > 1.
For each s we minimize over all ranks admitting a decomposition, which
is equivalent to using the minimum such rank in the infimum. -/
def exponent (T : ArrayTensor F X) (b : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ s r : ℕ, 1 ≤ s ∧ 1 ≤ r ∧ (T.power s).RankLE r ∧
    v = Real.logb (b : ℝ) (r : ℝ) / s}

end ArrayTensor

/-- Zhou, arXiv:2611.38525, Definition 3.26. -/
def sigma (F : Type*) [Field F] (k : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ (d : ℕ) (n : Fin k → ℕ) (T : ArrayTensor F (fun i => Fin (n i))),
    2 ≤ d ∧ (∀ i, n i ≤ d) ∧ (∃ x, T x ≠ 0) ∧ v = T.exponent d}

/-- One symbol at each end of every incident edge. -/
abbrev Leg {V : Type} (E : V → V → Prop) (d : ℕ) (i : V) :=
  {j // E i j} → Fin d

/-- The tensor of an undirected graph. The predicate E records both
orientations. Each undirected edge contributes a single equality constraint. -/
def graphTensor (F : Type*) [Field F] {V : Type} (E : V → V → Prop)
    (sym : ∀ i j, E i j → E j i) (d : ℕ) : ArrayTensor F (Leg E d) :=
  open Classical in fun x =>
    if ∀ i j (h : E i j), x i ⟨j,h⟩ = x j ⟨i,sym i j h⟩ then 1 else 0

end TensorFrontier
