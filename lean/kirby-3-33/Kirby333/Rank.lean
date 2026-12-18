import Kirby333.Basis

/-! Rank inequalities. The upper bounds use only finite generating sets. -/
noncomputable section
namespace Kirby333

variable {G K L : Type} [Group G] [Group K] [Group L]

theorem from_free [Group.FG G] {n : ℕ} (f : Free n →* G) (hf : Function.Surjective f) :
    Group.rank G ≤ n := by
  classical
  let S := Finset.univ.image (fun i : Fin n => f (FreeGroup.of i))
  let H := Subgroup.closure (S : Set G)
  have all : H = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨w,rfl⟩ := hf x
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact H.one_mem
    | of i => exact Subgroup.subset_closure (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    | inv_of i ih => rw [map_inv]; exact H.inv_mem ih
    | mul _ _ ih jh => rw [map_mul]; exact H.mul_mem ih jh
  exact (Group.rank_le (S := S) all).trans
    (Finset.card_image_le.trans (by simp))

theorem image_generates (f : G →* L) (H : Subgroup L)
    (S : Finset G) (gen : Subgroup.closure (S : Set G) = ⊤)
    (incl : ∀ x ∈ S, f x ∈ H) (x : G) : f x ∈ H := by
  have le : Subgroup.closure (S : Set G) ≤ H.comap f := (Subgroup.closure_le _).mpr incl
  exact le (show x ∈ Subgroup.closure (S : Set G) by rw [gen]; trivial)

theorem rank_sum_le [Group.FG G] [Group.FG K] [Group.FG L]
    (e : Monoid.Coprod G K ≃* L) : Group.rank L ≤ Group.rank G + Group.rank K := by
  classical
  obtain ⟨S,hS,gS⟩ := Group.rank_spec G
  obtain ⟨T,hT,gT⟩ := Group.rank_spec K
  let a := e.toMonoidHom.comp (Monoid.Coprod.inl : G →* Monoid.Coprod G K)
  let b := e.toMonoidHom.comp (Monoid.Coprod.inr : K →* Monoid.Coprod G K)
  let U := S.image a ∪ T.image b
  let H := Subgroup.closure (U : Set L)
  have all : H = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨w,rfl⟩ := e.surjective x
    induction w using Monoid.Coprod.induction_on with
    | inl x =>
      exact image_generates a H S gS (fun i hi => Subgroup.subset_closure
        (Finset.mem_union_left _ (Finset.mem_image_of_mem a hi))) x
    | inr x =>
      exact image_generates b H T gT (fun i hi => Subgroup.subset_closure
        (Finset.mem_union_right _ (Finset.mem_image_of_mem b hi))) x
    | mul _ _ ih jh => rw [map_mul]; exact H.mul_mem ih jh
  rw [← hS,← hT]
  exact (Group.rank_le (S := U) all).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

/-- Only the reverse inequality in Grushko is an input, used for the limit. -/
def Grushko : Prop :=
  ∀ (G K L : Type) [Group G] [Group K] [Group L] [Group.FG G] [Group.FG K] [Group.FG L],
    (Monoid.Coprod G K ≃* L) → Group.rank G + Group.rank K ≤ Group.rank L

end Kirby333
