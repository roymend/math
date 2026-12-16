import TensorFrontier.Uncolored

/-! # Sending a surviving monomial to its unique colored copy -/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP
open scoped Classical BigOperators
namespace TensorFrontier.Rainbow
open Robust

variable {k n r : ℕ} {F : Type} [Field F] {S E : Finset (Fin n)} {c : Fin n → Fin k}
  {x y : Word k n}

theorem Valid.term_eq (F : Type) [Field F] (r : ℕ) (v : Valid c x) :
    (project F r c).hom (term F r (vertices x)) =
      ∏ h : Slot k r, X ⟨h,restrictTo x h⟩ := by
  have good {E : Finset (Fin n)} (hE : E ∈ (vertices x).powersetCard r) : Good c E :=
    Set.InjOn.mono (mem_powersetCard.mp hE).1 v.good
  let f (E : Finset (Fin n)) (hE : E ∈ (vertices x).powersetCard r) : Slot k r :=
    ⟨E.image c,(card_image_of_injOn (good hE)).trans (mem_powersetCard.mp hE).2⟩
  rw [term,map_prod]
  refine prod_bij' f (fun h _ => h.val.image x) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro h _
    exact mem_powersetCard.mpr ⟨image_mono x (subset_univ _),
      (card_image_of_injective _ v.inj).trans h.2⟩
  · intro E hE
    change (E.image c).image x = E
    rw [image_image]
    exact image_congr (g := id) (fun _ hi => v.decode ((mem_powersetCard.mp hE).1 hi)) |>.trans
      image_id
  · intro h hj
    apply Subtype.ext
    change (h.val.image x).image c = h.val
    rw [image_image,show c ∘ x = id from funext v,image_id]
  · intro E hE
    exact (good hE).entry F (mem_powersetCard.mp hE).2 v (mem_powersetCard.mp hE).1

theorem projection_eq (hr : 2 ≤ r) (hk : r ≤ k) (c : Fin n → Fin k)
    (w : Finset (Fin n) → F) :
    (project F r c).hom (polynomial k r w) = Robust.polynomial r (weights c w) := by
  let A := univ.filter (Valid c)
  have sub : A.image vertices ⊆ (univ : Finset (Fin n)).powersetCard k := by
    intro S hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2.size⟩
  have inj : Set.InjOn (vertices (k := k) (n := n)) (A : Set (Word k n)) := by
      intro a ha b hb eq
      change a ∈ A at ha
      change b ∈ A at hb
      exact Valid.unique (mem_filter.mp ha).2 (mem_filter.mp hb).2 eq
  rw [polynomial,map_sum,← sum_subset sub]
  · rw [sum_image inj,Robust.polynomial,← sum_subset (subset_univ A)]
    · apply sum_congr rfl
      intro x hx
      have v := (mem_filter.mp hx).2
      rw [map_mul,v.term_eq F r]
      simp [Projection.hom,weights,v]
    · intro x _ hx
      have bad : ¬ Valid c x := fun v => hx (mem_filter.mpr ⟨mem_univ _,v⟩)
      simp [weights,bad]
  · intro S hS miss
    have sz := (mem_powersetCard.mp hS).2
    have bad : ¬ Good c S := by
      intro g
      obtain ⟨x,v,e⟩ := g.tuple sz
      exact miss (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,v⟩,e⟩)
    rw [map_mul,collapse F hr hk sz bad,mul_zero]

end TensorFrontier.Rainbow
