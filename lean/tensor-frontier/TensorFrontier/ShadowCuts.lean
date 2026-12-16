import TensorFrontier.ShadowBounds
import TensorFrontier.Witness

/-!
# A large grid or a high binary tree forces large width

In a tree decomposition, stop at the first balanced subtree of the
evaluation plan. In a path decomposition, read off all prefixes.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Pattern
namespace Shadow

variable {G : IncidenceGraph} {P : Pattern} {k : ℕ}
  {U A B : Finset P.V} {x : P.V} (H : Shadow G P)

include H

theorem balanced (size : 3 ≤ Fintype.card G.V) (plan : P.Plan .circuit k U)
    (bd : (boundary U).card ≤ k+1)
    (big : Fintype.card G.V < 3 * (H.inside U).card) :
    ∃ A : Finset P.V, (boundary A).card ≤ k+1 ∧
      Fintype.card G.V < 3 * (H.inside A).card ∧
      3 * (H.inside A).card ≤ 2 * Fintype.card G.V := by
  induction plan with
  | empty => simp at big
  | @split A B k _ _ _ cut _ _ left right =>
    by_cases eq : 3 * (H.inside (A ∪ B)).card ≤ 2 * Fintype.card G.V
    · exact ⟨_,bd,big,eq⟩
    by_cases hA : Fintype.card G.V < 3 * (H.inside A).card
    · exact left ((card_le_card cut.boundary_sub).trans bd) hA
    apply right ((card_le_card (sub_right cut)).trans bd)
    have := H.union_le (A := A) (B := B)
    omega
  | @remove x A k _ _ b _ ih =>
    by_cases eq : 3 * (H.inside (insert x A)).card ≤ 2 * Fintype.card G.V
    · exact ⟨_,bd,big,eq⟩
    have := H.ins_le (x := x) (A := A)
    exact ih (smaller (b (by decide))) (by omega)

theorem avoids (reg : State.Regular G) (plan : P.Plan .abp k U)
    (bd : (boundary U).card ≤ k+1) :
    ABPFirstCut.Avoids (G.cutFamily (3*(k+1))) (H.inside U) := by
  induction plan with
  | empty =>
    rw [H.empty]
    exact ABPFirstCut.avoids_empty (G.empty_notMem_cutFamily _)
  | split no => exact (no rfl).elim
  | @remove x A k _ _ b _ ih =>
    have old := ih (smaller (b (by decide)))
    rcases H.ins (x := x) (A := A) with eq|⟨v,hv,eq⟩
    · rw [eq]; exact old
    apply ABPFirstCut.avoids_of_erase (i := v)
    · rw [eq]; exact mem_insert_self ..
    · rw [G.mem_cutFamily,not_lt]
      exact (H.edge_le reg _).trans (Nat.mul_le_mul_left _ bd)
    rw [eq,erase_insert hv]
    exact old

omit H

theorem grid {n : ℕ} (H : Shadow (Split.graph n) P)
    (hn : 9*(k+1) < n) : ¬P.Width .circuit k := by
  intro hw
  have ord := Split.order n
  have hn' : 1 ≤ n := by omega
  have size : 3 ≤ Fintype.card (Split.graph n).V := by
    rw [ord]
    nlinarith
  obtain ⟨A,bd,lo,hi⟩ := H.balanced size hw.plan (by simp [boundary]) (by
    rw [H.full,card_univ]
    omega)
  have hc := card_add_card_compl (H.inside A)
  have cut := Split.balanced (H.inside A) hn' (by omega) (by omega)
  have up := H.edge_le (State.Family.grid n hn').regular A
  change n ≤ 3 * ((Split.graph n).boundaryEdges (H.inside A)).card at cut
  omega

theorem tree (H : Shadow (BinaryTree.graph (2*(3*(k+1))+1)) P) : ¬P.Width .abp k := by
  intro hw
  have h := H.avoids (State.Family.tree _ (Nat.succ_pos _)).regular hw.plan
    (by simp [boundary])
  rw [H.full] at h
  exact ABPFirstCut.not_avoids_univ
    (IncidenceGraph.hitsEveryOrder_cutFamily _ (BinaryTree.not_cutwidth_odd _)) h


end Shadow
end TensorFrontier.Hom
