import TensorFrontier.Build

/-! # Soundness for division-free arithmetic formulas -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
namespace Build
variable {F σ : Type} [Field F] {m : Model} {A B : Set (MvPolynomial σ F)}
  {p q : MvPolynomial σ F} {s t : ℕ}

open OAI.MatrixMultiplication.Arithmetic

theorem formula (h : Build .formula A s p) (init : ∀ x ∈ A, HasFormula 0 x) :
    HasFormula s p := by
  induction h with
  | given hx => exact init _ hx
  | unit => exact ⟨.constant 1,map_one C,le_rfl⟩
  | nil => exact ⟨.constant 0,map_zero C,le_rfl⟩
  | add _ _ i j =>
    obtain ⟨e,rfl,h⟩ := i init
    obtain ⟨f,rfl,g⟩ := j init
    exact ⟨.add e f,rfl,Nat.succ_le_succ (Nat.add_le_add h g)⟩
  | sub _ _ i j =>
    obtain ⟨e,rfl,h⟩ := i init
    obtain ⟨f,rfl,g⟩ := j init
    exact ⟨.sub e f,rfl,Nat.succ_le_succ (Nat.add_le_add h g)⟩
  | mul _ _ _ i j =>
    obtain ⟨e,rfl,h⟩ := i init
    obtain ⟨f,rfl,g⟩ := j init
    exact ⟨.mul e f,rfl,Nat.succ_le_succ (Nat.add_le_add h g)⟩
  | scale c _ i =>
    obtain ⟨e,rfl,h⟩ := i init
    exact ⟨.mul e (.constant c),rfl,Nat.succ_le_succ h⟩
  | var x _ i =>
    obtain ⟨e,rfl,h⟩ := i init
    exact ⟨.mul e (.input x),rfl,Nat.succ_le_succ h⟩
  | share no => exact (no rfl).elim
  | relax _ le i =>
    obtain ⟨e,rfl,h⟩ := i init
    exact ⟨e,rfl,h.trans le⟩

end Build
end TensorFrontier
