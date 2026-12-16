import TensorFrontier.Spread

/-! # Splitting a region along a failed linkage -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Mesh
variable {P : Pattern} {w k : ℕ} {x y z : P.V}

variable {I : Type} {i j : I} {C A B D S T : Finset P.V} {H : I → Finset P.V}

theorem tight_gap (bad : ¬ Linked P.Adj C (near A) (near B) k) :
    ∃ q : Gap C A B, Best q ∧ q.wall.card < k := by
  obtain ⟨p,hp⟩ := barrier (Sweep.adjSym P) bad
  have h : ∃ n, ∃ d : Gap C A B, d.wall.card = n := ⟨_,p,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec h
  have m : Best q := fun d => hq.le.trans (Nat.find_min' h ⟨d,rfl⟩)
  exact ⟨q,m,lt_of_le_of_lt (m p) hp⟩

theorem proper_side (q : Gap C A B) (ha : (active C A).Nonempty) : q.right ⊂ C := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨a,t⟩ := mem_inter.mp hx
  obtain ⟨y,hy,e⟩ := near_iff.mp t
  exact ⟨q.rs,fun sub => q.src (near_iff.mpr ⟨_,a,e.symm⟩) (sub hy)⟩

theorem Cover.side (h : Cover k C H) (q : Gap C (H i) (H j)) (m : Best q)
    (small : q.wall.card ≤ k) : ∃ K : I → Finset P.V, Cover k q.right K := by
  let D := H i ∪ (C \ q.right)
  let T := spread (H i) D
  have sub : T ⊆ D := filter_subset ..
  have n (x) (hx : x ∈ H i) : x ∉ C := h.out hx
  have out (x) (hx : x ∈ T) : x ∉ q.right := by
    rcases mem_union.mp (sub hx) with a|b
    · exact fun hr => n _ a (q.rs hr)
    · exact (mem_sdiff.mp b).2
  have wall {x} (hx : x ∈ boundary q.right) (loc : x ∈ H i ∪ C) : x ∈ q.wall := by
    obtain ⟨nr,y,hy,e⟩ := boundary_iff.mp hx
    have no : x ∉ H i := fun u => q.src (near_iff.mpr ⟨_,u,e.symm⟩) hy
    exact q.in_wall.mpr ⟨(mem_union.mp loc).resolve_left no,fun l => q.no l hy e,nr⟩
  have loc : T ⊆ H i ∪ C := sub.trans (union_subset_union Subset.rfl sdiff_subset)
  refine h.replace q.rs i T (spread_solid subset_union_left (h.solid i)) out loc ?_ ?_
  · exact fun _ hx u => fill_wall q m n (wall hx u)
  · have le : active q.right T ⊆ q.wall := by
      intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      exact wall (boundary_iff.mpr ⟨out x a,near_iff.mp b⟩) (loc a)
    exact (card_le_card le).trans small

theorem reunite (pa : P.Plan .circuit w A) (pb : P.Plan .circuit w B) (cut : Apart A B) :
    P.Plan .circuit w (A ∪ B) := by
  rcases eq_empty_or_nonempty A with rfl|a
  · rw [empty_union];exact pb
  rcases eq_empty_or_nonempty B with rfl|b
  · rw [union_empty];exact pa
  exact .split (by decide) a b cut pa pb

theorem fill (plan : P.Plan .circuit w D) (sub : D ⊆ C)
    (bd : (boundary C).card + (C \ D).card ≤ w) : P.Plan .circuit w C := by
  have step (S : Finset P.V) (hs : S ⊆ C) : P.Plan .circuit w (S ∪ D) := by
    induction S using Finset.induction_on with
    | empty => simpa
    | @insert v S n ih =>
      rw [insert_union]
      have p := ih ((subset_insert ..).trans hs)
      by_cases hv : v ∈ S ∪ D
      · rwa [insert_eq_of_mem hv]
      refine .remove hv (by simp) (fun _ => ?_) p
      have u : insert v (S ∪ D) ⊆ C := by rw [← insert_union];exact union_subset hs sub
      have s : boundary (insert v (S ∪ D)) ⊆ boundary C ∪ (C \ D) := by
        intro x hx
        obtain ⟨no,y,hy,e⟩ := boundary_iff.mp hx
        by_cases t : x ∈ C
        · exact mem_union_right _ (mem_sdiff.mpr
            ⟨t,fun q => no (mem_insert_of_mem (mem_union_right _ q))⟩)
        · exact mem_union_left _ (boundary_iff.mpr ⟨t,_,u hy,e⟩)
      exact (card_le_card s).trans ((card_union_le ..).trans bd)
  have p := step C Subset.rfl
  rwa [union_eq_left.mpr sub] at p

theorem combine (q : Gap C A B) (pl : P.Plan .circuit w q.left)
    (pr : P.Plan .circuit w q.right)
    (bd : (boundary C).card + q.wall.card ≤ w) : P.Plan .circuit w C := by
  have cut : Apart q.left q.right :=
    ⟨disjoint_left.mpr (fun _ hx => q.apart hx),fun _ hx _ hy => q.no hx hy⟩
  apply fill (reunite pl pr cut) (union_subset q.ls q.rs)
  have sub : C \ (q.left ∪ q.right) ⊆ q.wall := by
    intro x hx; rwa [q.in_wall,← not_or,← mem_union,← mem_sdiff]
  exact (Nat.add_le_add_left (card_le_card sub) _).trans bd

end Mesh
end TensorFrontier.Hom
