import TensorFrontier.Branches
import TensorFrontier.Witness

/-! # The three witness families have no parallel edges -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern
variable {P : Pattern} {G : IncidenceGraph} {V : Type} {E : V → V → Prop}

open IncidenceGraph

theorem path_simple (n : ℕ) : Simple (path n) := by
  intro e f he
  simp only [path,Fin.ext_iff] at he ⊢
  omega

theorem grid_simple (n : ℕ) : Simple (Split.graph n) := by
  rintro (⟨i,j⟩|⟨i,j⟩|⟨i,j⟩) (⟨u,v⟩|⟨u,v⟩|⟨u,v⟩) he <;>
    simp [Split.graph,path,Fin.ext_iff] at he ⊢ <;> omega

open BinaryTree in
theorem tree_simple (j : ℕ) : Simple (BinaryTree.graph j) := by
  intro e f he
  have lt (e) : level j (left j e) < level j (right j e) := by
    simpa only [parent_right] using parent_lt j (right j e) (right_ne_root _ _)
  rcases he with h|⟨l,r⟩
  · exact right_injective j h.2
  · change left j e = right j f at l
    change right j e = left j f at r
    have h := lt e
    rw [l,r] at h
    exact (h.not_ge (lt f).le).elim

theorem family_simple {m : Model} (h : State.Family m G) : Simple G := by
  cases h with
  | path => exact path_simple _
  | tree => exact tree_simple _
  | grid => exact grid_simple _

end TensorFrontier.Hom
