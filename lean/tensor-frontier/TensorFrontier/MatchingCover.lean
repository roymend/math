import TensorFrontier.MatchingWitness

/-! # Endpoints of a maximal matching form a two-sided vertex cover -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover
variable {G : Pattern} {k : ℕ}

structure Pins (G : Pattern) where
  L : Finset G.L
  R : Finset G.R
  hit : ∀ e : G.E, G.left e ∈ L ∨ G.right e ∈ R

private theorem larger {A B : Type} {S : Finset A} {x : A} {f : A → B}
    (h : Set.InjOn f ↑S) (a : f x ∉ S.image f) : Set.InjOn f ↑(insert x S) := by
  intro i hi j hj e
  rw [mem_coe,mem_insert] at hi hj
  rcases hi with rfl|u <;> rcases hj with rfl|v
  · rfl
  · exact (a (mem_image.mpr ⟨_,v,e.symm⟩)).elim
  · exact (a (mem_image.mpr ⟨_,u,e⟩)).elim
  · exact h u v e

theorem pins (h : ¬ Matching G k) :
    ∃ P : Pins G, P.L.card < k ∧ P.R.card < k := by
  let B := univ.filter fun S : Finset G.E => Set.InjOn G.left ↑S ∧ Set.InjOn G.right ↑S
  have base : B.Nonempty := ⟨∅,by simp [B]⟩
  obtain ⟨S,s,maximal⟩ := exists_max_image B Finset.card base
  obtain ⟨l,r⟩ := (mem_filter.mp s).2
  have bound : S.card < k := by
    by_contra! le
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card ↥S by simpa using le)
    refine h ⟨fun i => (a i).val,fun i j e => ?_,fun i j e => ?_⟩
    · exact a.injective (Subtype.ext (l (a i).property (a j).property e))
    · exact a.injective (Subtype.ext (r (a i).property (a j).property e))
  have hit (e : G.E) : G.left e ∈ S.image G.left ∨ G.right e ∈ S.image G.right := by
    by_contra! t
    have out : e ∉ S := fun he => t.1 (mem_image_of_mem _ he)
    have hi := maximal (insert e S) (mem_filter.mpr
      ⟨mem_univ _,larger l t.1,larger r t.2⟩)
    rw [card_insert_of_notMem out] at hi
    omega
  exact ⟨⟨_,_,hit⟩,card_image_le.trans_lt bound,card_image_le.trans_lt bound⟩

end TensorFrontier.Hom.Inj.Cover
