import TensorFrontier.MatchingCover
import TensorFrontier.ZoneConversion

/-!
# Covers bound all three width parameters

All vertices outside the cover are independent. The path order scans
them while retaining the cover. For treedepth they are separate leaves,
and only the vertices in the cover require a stack of roots.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover
open Pattern
variable {P : Pattern} {C A : Finset P.V} {m : Model}

def Covers (C : Finset P.V) := ∀ i j, P.Adj i j → i ∈ C ∨ j ∈ C

theorem Covers.boundary (h : Covers C) (d : ∀ i ∈ A, i ∉ C) :
    (Pattern.boundary A).card ≤ C.card := by
  apply card_le_card
  intro v hv
  obtain ⟨_,w,hw,e⟩ := boundary_iff.mp hv
  exact (h v w e).resolve_right (d w hw)

theorem Covers.leaves (h : Covers C) (d : ∀ i ∈ A, i ∉ C) :
    P.Plan .formula 1 A := by
  induction A using Finset.induction_on with
  | empty => exact .empty _
  | @insert i A no ih =>
    have l : P.Plan .formula 1 {i} := by simpa using depth_card ({i} : Finset P.V)
    rcases A.eq_empty_or_nonempty with rfl|live
    · exact l
    have r : ∀ j ∈ A, j ∉ C := fun j hj => d j (mem_insert_of_mem hj)
    have cut : Apart {i} A := by
      refine ⟨disjoint_singleton_left.mpr no,?_⟩
      intro j hj v hv e
      obtain rfl := mem_singleton.mp hj
      exact (h _ _ e).elim (d _ (mem_insert_self ..)) (r _ hv)
    rw [← singleton_union]
    exact .split (by decide) (singleton_nonempty _) live cut l (ih r)

theorem Covers.scan (h : Covers C) (d : ∀ i ∈ A, i ∉ C) (other : m ≠ .formula) :
    P.Plan m (C.card+1) A := by
  induction A using Finset.induction_on with
  | empty => exact .empty _
  | @insert i A no ih =>
    exact .remove no (by simp) (fun _ => (h.boundary d).trans (Nat.le_succ _))
      (by rw [ite_eq_right other];exact ih (fun j hj => d _ (mem_insert_of_mem hj)))

def stack (m : Model) (C B : Finset P.V) :=
  if m = .formula then B.card+1 else C.card+1

theorem Covers.restore (h : Covers C) (m : Model) (B : Finset P.V) (sub : B ⊆ C) :
    P.Plan m (stack m C B) (B ∪ Cᶜ) := by
  induction B using Finset.induction_on with
  | empty =>
    rw [empty_union]
    have d : ∀ i ∈ Cᶜ, i ∉ C := fun _ p => mem_compl.mp p
    by_cases eq : m = .formula
    · subst m
      simpa [stack] using h.leaves d
    · rw [stack,ite_eq_right eq]
      exact h.scan d eq
  | @insert i B out ih =>
    have ic := sub (mem_insert_self ..)
    have smaller := ih (fun _ v => sub (mem_insert_of_mem v))
    rw [insert_union]
    have lim : Pattern.boundary (insert i (B ∪ Cᶜ)) ⊆ C := by
      intro j hj
      by_contra no
      exact (boundary_iff.mp hj).1 (mem_insert_of_mem (mem_union_right _ (mem_compl.mpr no)))
    refine .remove (by simp [out,ic]) (by intro a; simp [stack,a]) (fun ne => ?_) ?_
    · rw [stack,ite_eq_right ne]
      exact (card_le_card lim).trans (Nat.le_succ _)
    · by_cases eq : m = .formula
      · simpa [stack,eq,card_insert_of_notMem out] using smaller
      · simpa [stack,eq] using smaller

theorem Covers.width (h : Covers C) (m : Model) : P.Width m (C.card+1) := by
  apply Plan.width
  simpa [stack] using h.restore m C (Subset.refl _)

end TensorFrontier.Hom.Inj.Cover
