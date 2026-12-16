import TensorFrontier.ShadowCuts
import TensorFrontier.ShadowPath

/-! # Fixed width obstructions for the three kinds of competing expressions -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

theorem obstruction (m : Model) (k : ℕ) :
    ∃ (G : IncidenceGraph) (t : State.Family m G), ∀ (P : Pattern) (B : ℕ),
      P.Width m k → ¬Net.Eligible ⟨G,t.regular⟩ P B := by
  have aux : ∃ G : IncidenceGraph, State.Family m G ∧
      ∀ P : Pattern, Shadow G P → ¬P.Width m k := by
    cases m with
    | circuit =>
      exact ⟨_, .grid (9*(k+1)+1) (Nat.succ_pos _),
        fun _ H => H.grid (Nat.lt_succ_self _)⟩
    | abp =>
      exact ⟨_, .tree (2*(3*(k+1))+1) (Nat.succ_pos _),fun _ H => H.tree⟩
    | formula =>
      have pos : 0 < 2^k := by positivity
      exact ⟨_, .path (2^k+1) (by omega),fun _ H => H.path (Nat.le_succ _)⟩
  obtain ⟨G,t,bad⟩ := aux
  refine ⟨G,t,?_⟩
  rintro P B hw ⟨a,r,_,h⟩
  exact bad P h.shadow hw

end TensorFrontier.Hom
