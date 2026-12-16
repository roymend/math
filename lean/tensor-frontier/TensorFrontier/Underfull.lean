import TensorFrontier.Banks

/-! # One elimination step at a bank with capacity to spare -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Mesh
variable {P : Pattern} {w k : ℕ} {x y z : P.V}

variable {I : Type} {i j : I} {C A B D S T : Finset P.V} {H : I → Finset P.V}

theorem Cover.underfull (h : Cover k C H) (ne : C.Nonempty)
    (small : (active C (H i)).card < k) :
    ∃ v ∈ C, ∃ K : I → Finset P.V, Cover k (C.erase v) K := by
  obtain ⟨v,hv,contact⟩ : ∃ v ∈ C, (active C (H i)).Nonempty →
      ∃ x ∈ H i, P.Adj x v := by
    by_cases hit : (active C (H i)).Nonempty
    · obtain ⟨x,hx⟩ := hit
      obtain ⟨a,b⟩ := mem_inter.mp hx
      obtain ⟨v,hv,e⟩ := near_iff.mp b
      exact ⟨v,hv,fun _ => ⟨x,a,e⟩⟩
    exact ⟨ne.choose,ne.choose_spec,fun u => (hit u).elim⟩
  let T := if (active C (H i)).Nonempty then insert v (H i) else {v}
  have loc : T ⊆ insert v (H i) := by
    unfold T
    split
    · exact Subset.rfl
    · exact singleton_subset_iff.mpr (mem_insert_self ..)
  have mem : v ∈ T := by unfold T; split <;> simp
  have keep {x} (hx : x ∈ boundary (C.erase v)) (on : x ∈ H i ∪ C) :
      x ∈ insert v (active C (H i)) := by
    obtain ⟨no,a⟩ := boundary_iff.mp hx
    by_cases eq : x = v
    · exact mem_insert.mpr (.inl eq)
    have u := (mem_union.mp on).resolve_right fun t => no (mem_erase.mpr ⟨eq,t⟩)
    exact mem_insert_of_mem (mem_inter.mpr ⟨u,near_mono (erase_subset ..) (near_iff.mpr a)⟩)
  have sub : T ⊆ H i ∪ C := loc.trans (insert_subset (mem_union_right _ hv) subset_union_left)
  have out (x) (hx : x ∈ T) : x ∉ C.erase v := by
    rcases mem_insert.mp (loc hx) with rfl|r
    · exact notMem_erase _ _
    · exact fun e => h.out r (mem_erase.mp e).2
  refine ⟨v,hv,h.replace (erase_subset ..) i T ?_ out sub ?_ ?_⟩
  · unfold T
    split
    · next hit =>
      obtain ⟨x,hx,e⟩ := contact hit
      convert (solid_one v).bridge (h.solid i) (Sweep.adjSym P) (mem_singleton_self _) hx e.symm using 1
      ext; simp
    · exact solid_one _
  · intro x hx t
    rcases mem_insert.mp (keep hx t) with rfl|r
    · exact mem
    rw [show T = insert v (H i) from ite_eq_left ⟨x,r⟩]
    exact mem_insert_of_mem (mem_inter.mp r).1
  · have s : active (C.erase v) T ⊆ insert v (active C (H i)) := by
      intro x hx
      obtain ⟨u,r⟩ := mem_inter.mp hx
      exact keep (boundary_iff.mpr ⟨out x u,near_iff.mp r⟩) (sub u)
    exact (card_le_card s).trans ((card_insert_le ..).trans small)

end Mesh
end TensorFrontier.Hom
