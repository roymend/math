import TensorFrontier.Underfull
import TensorFrontier.DivideRegion

/-!
# A mesh from high treewidth

Width greater than `|I|*k+k` suffices for `I` disjoint connected
banks with `k` disjoint routes between each prescribed pair through
the remaining region. Different pairs are handled separately here.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Mesh
variable {P : Pattern} {w k : ℕ} {x y z : P.V}

variable {I : Type} {i j : I} {C A B D S T : Finset P.V} {H : I → Finset P.V}

structure Rich (k : ℕ) (C : Finset P.V) (H : I → Finset P.V) : Prop extends Cover k C H where
  live : ∀ i, (H i).Nonempty
  linked : ∀ i j, Linked P.Adj C (near (H i)) (near (H j)) k

variable [Fintype I]

theorem Cover.plan (h : Cover k C H) (pos : 0 < k)
    (no : ¬ ∃ (D : Finset P.V) (K : I → Finset P.V), Rich k D K) :
    P.Plan .circuit (Fintype.card I*k+k) C := by
  induction C using Finset.strongInductionOn generalizing H with
  | _ C ih =>
    rcases eq_empty_or_nonempty C with rfl|ne
    · exact .empty _
    by_cases small : ∃ i, (active C (H i)).card < k
    · obtain ⟨i,hi⟩ := small
      obtain ⟨v,hv,K,hk⟩ := h.underfull ne hi
      have p := ih _ (erase_ssubset hv) hk
      have r : (boundary (insert v (C.erase v))).card ≤ Fintype.card I*k :=
        by rw [insert_erase hv];exact h.bd
      rw [← insert_erase hv]
      exact .remove (notMem_erase v C) (by simp) (fun _ => r.trans (Nat.le_add_right ..)) p
    push Not at small
    have full (i) : (active C (H i)).Nonempty := card_pos.mp (pos.trans_le (small i))
    have bad : ∃ i j, ¬ Linked P.Adj C (near (H i)) (near (H j)) k := by
      by_contra! link
      exact no ⟨C,H,h,fun i => (full i).mono inter_subset_left,link⟩
    obtain ⟨i,j,b⟩ := bad
    obtain ⟨q,m,s⟩ := tight_gap b
    obtain ⟨R,r⟩ := h.side q m s.le
    have sw : (q.swap (Sweep.adjSym P)).wall.card ≤ k := by rw [Cut.swap_wall];exact s.le
    obtain ⟨L,l⟩ := h.side _ (best_swap m) sw
    exact combine q (ih _ (proper_side (q.swap (Sweep.adjSym P)) (full j)) l)
      (ih _ (proper_side q (full i)) r) (Nat.add_le_add h.bd s.le)

theorem of_width (pos : 0 < k) (bad : ¬ P.Width .circuit (Fintype.card I*k+k)) :
    ∃ (C : Finset P.V) (H : I → Finset P.V), Rich k C H := by
  by_contra no
  exact bad ((Cover.empty P I k).plan pos no).width

end Mesh
end TensorFrontier.Hom
