import TensorFrontier.Shadow
import TensorFrontier.OrderPlan

/-! # Projected cuts and their cardinalities -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Pattern
namespace Shadow

variable {G : IncidenceGraph} {P : Pattern} {k : ℕ}
  {U A B : Finset P.V} {x : P.V} (H : Shadow G P)

def inside (U : Finset P.V) : Finset G.V := univ.filter fun u => H.hub u ∈ U

@[simp] theorem mem {v : G.V} : v ∈ H.inside U ↔ H.hub v ∈ U := by simp [inside]
@[simp] theorem empty : H.inside ∅ = ∅ := by ext; simp
@[simp] theorem full : H.inside univ = univ := by ext; simp

theorem ins : H.inside (insert x A) = H.inside A ∨
    ∃ v ∉ H.inside A, H.inside (insert x A) = insert v (H.inside A) := by
  by_cases hy : ∃ u, H.hub u = x
  · obtain ⟨u,rfl⟩ := hy
    have eq : H.inside (insert (H.hub u) A) = insert u (H.inside A) := by
      ext v
      simp [H.recover.injective.eq_iff]
    by_cases hu : u ∈ H.inside A
    · exact Or.inl (eq.trans (insert_eq_of_mem hu))
    exact Or.inr ⟨u,hu,eq⟩
  · push Not at hy
    left
    ext v
    simp [hy v]

theorem ins_le : (H.inside (insert x A)).card ≤ (H.inside A).card + 1 := by
  rcases H.ins (x := x) (A := A) with e|⟨u,_,e⟩
  · simp [e]
  · rw [e]; exact card_insert_le ..

theorem union_le : (H.inside (A ∪ B)).card ≤ (H.inside A).card + (H.inside B).card := by
  have e : H.inside (A ∪ B) = H.inside A ∪ H.inside B := by ext; simp
  rw [e]
  exact card_union_le ..

theorem edge_le (reg : State.Regular G) (U : Finset P.V) :
    (G.boundaryEdges (H.inside U)).card ≤ 3 * (boundary U).card := by
  let D (x : P.V) := univ.image (fun e : G.Incident (H.label x) => e.val)
  have sub : G.boundaryEdges (H.inside U) ⊆ (boundary U).biUnion D := by
    intro e he
    have hx : ¬(H.hub (G.left e) ∈ U ↔ H.hub (G.right e) ∈ U) := by
      simpa [IncidenceGraph.boundaryEdges] using he
    obtain ⟨v,hv,hp⟩ := H.cross U e hx
    exact mem_biUnion.mpr ⟨v,hv,mem_image.mpr
      ⟨⟨e,hp.imp Eq.symm Eq.symm⟩,mem_univ _,rfl⟩⟩
  have deg (x : P.V) : (D x).card ≤ 3 :=
    card_image_le.trans ((card_univ.trans_le (reg.degree (H.label x))))
  calc
    _ ≤ ∑ x ∈ boundary U, (D x).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _x ∈ boundary U, 3 := sum_le_sum fun x _ => deg x
    _ = _ := by simp [Nat.mul_comm]

theorem smaller {k : ℕ} (bd : (boundary (insert x A)).card ≤ k) :
    (boundary A).card ≤ k+1 :=
  (card_le_card boundary_insert).trans
    ((card_insert_le ..).trans (Nat.succ_le_succ bd))

theorem sub_right (cut : Apart A B) : boundary B ⊆ boundary (A ∪ B) := by
  rw [union_comm A B]
  exact cut.symm.boundary_sub


end Shadow
end TensorFrontier.Hom
