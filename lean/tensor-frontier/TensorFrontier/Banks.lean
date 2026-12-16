import TensorFrontier.Frontier

/-!
# Connected sets along the boundary of a recursive region

The excluded-grid proof uses the idea of a mesh as in Diestel,
*Graph Theory*, 2nd ed., §12.4. We keep arbitrary connected sets.
Each set is charged only for the vertices still touching the region.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Mesh
variable {P : Pattern} {w k : ℕ} {x y z : P.V}

variable {I : Type} {i j : I} {C A B D S T : Finset P.V} {H : I → Finset P.V}

def near (A : Finset P.V) := univ.filter (fun x => ∃ y ∈ A, P.Adj x y)

theorem near_iff : x ∈ near A ↔ ∃ y ∈ A, P.Adj x y := by simp [near]

theorem near_mono (sub : A ⊆ B) : near A ⊆ near B := by
  intro x hx
  obtain ⟨y,hy,e⟩ := near_iff.mp hx
  exact near_iff.mpr ⟨y,sub hy,e⟩

def active (C A : Finset P.V) := A ∩ near C

/-- The connected sets are called banks. A bank may be empty until needed. -/
structure Cover (k : ℕ) (C : Finset P.V) (H : I → Finset P.V) : Prop where
  out : ∀ ⦃i x⦄, x ∈ H i → x ∉ C
  sep : ∀ ⦃i j x⦄, x ∈ H i → x ∈ H j → i = j
  solid : ∀ i, Solid P.Adj (H i)
  cover : ∀ ⦃x⦄, x ∈ boundary C → ∃ i, x ∈ H i
  cap : ∀ i, (active C (H i)).card ≤ k

namespace Cover

theorem empty (P : Pattern) (I : Type) (k : ℕ) :
    Cover k (univ : Finset P.V) (fun _ : I => ∅) := by
  constructor
  · simp
  · simp
  · simp [Solid]
  · simp [boundary_iff]
  · simp [active]

theorem bd [Fintype I] (h : Cover k C H) :
    (boundary C).card ≤ Fintype.card I * k := by
  have sub : boundary C ⊆ univ.biUnion (fun i => active C (H i)) := by
    intro x hx
    obtain ⟨i,hi⟩ := h.cover hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hi,near_iff.mpr (boundary_iff.mp hx).2⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := univ) (fun i _ => h.cap i)

/-- Replacing one bank suffices when the discarded part of the region
can be reached from that bank up to the entire new boundary. -/
theorem replace (h : Cover k C H) (sub : D ⊆ C) (i : I) (T : Finset P.V)
    (solid : Solid P.Adj T) (out : ∀ x ∈ T, x ∉ D)
    (loc : T ⊆ H i ∪ C) (keep : ∀ x ∈ boundary D, x ∈ H i ∪ C → x ∈ T)
    (cap : (active D T).card ≤ k) :
    ∃ K : I → Finset P.V, Cover k D K := by
  let K := Function.update H i T
  have old {j} (ne : j ≠ i) : K j = H j := Function.update_of_ne ne ..
  have new : K i = T := Function.update_self ..
  have cross {j x} (ne : j ≠ i) (hx : x ∈ K j) (hy : x ∈ K i) : False := by
    rw [old ne] at hx
    rw [new] at hy
    exact (mem_union.mp (loc hy)).elim (fun u => ne (h.sep hx u)) (h.out hx)
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · intro j x hx
    by_cases e : j = i
    · rw [e,new] at hx;exact out _ hx
    rw [old e] at hx;exact fun t => h.out hx (sub t)
  · intro j l x hx hy
    by_cases ej : j = i
    · subst j
      exact (show l = i by by_contra n;exact cross n hy hx).symm
    by_cases el : l = i
    · subst l;exact (cross ej hx hy).elim
    rw [old ej] at hx;rw [old el] at hy
    exact h.sep hx hy
  · intro j
    by_cases e : j = i
    · rw [e,new];exact solid
    rw [old e];exact h.solid _
  · intro x hx
    by_cases on : x ∈ H i ∪ C
    · exact ⟨i,by rw [new];exact keep x hx on⟩
    have n : x ∉ C := fun u => on (mem_union_right _ u)
    obtain ⟨j,hj⟩ := h.cover (boundary_iff.mpr ⟨n,near_iff.mp
      (near_mono sub (near_iff.mpr (boundary_iff.mp hx).2))⟩)
    have ne : j ≠ i := by rintro rfl;exact on (mem_union_left _ hj)
    exact ⟨j,by rw [old ne];exact hj⟩
  · intro j
    by_cases e : j = i
    · rw [e,new];exact cap
    rw [old e]
    exact (card_le_card (inter_subset_inter Subset.rfl (near_mono sub))).trans (h.cap j)

end Cover

end Mesh
end TensorFrontier.Hom
