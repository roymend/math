import TensorFrontier.LeastSupport

/-! # Many orbits from moving the names of a minimal support -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

variable {n : ℕ} {S T U : Finset (Name n)} {i j : Name n} {π ρ : Γ n}

def onSide (S : Finset (Name n)) (b : Bool) := S.filter (fun i => i.1 = b)

theorem split_side (S : Finset (Name n)) :
    (onSide S false).card + (onSide S true).card = S.card := by
  simpa [onSide] using card_filter_add_card_filter_not (s := S) (fun i => i.1 = false)

theorem relocate {b : Bool} (h : U ⊆ onSide S b)
    (t : T ⊆ onSide (univ \ S) b) (eq : U.card = T.card) :
    ∃ π, S.image (ix π) = (S \ U) ∪ T := by
  induction U using Finset.induction_on generalizing T with
  | empty =>
    have : T = ∅ := card_eq_zero.mp (eq.symm.trans card_empty)
    exact ⟨1,by simp [this,show ix (1 : Γ n) = id from rfl]⟩
  | @insert i U no ih =>
    obtain ⟨hi,b1⟩ := mem_filter.mp (h (mem_insert_self ..))
    have u : U ⊆ onSide S b := (subset_insert ..).trans h
    rw [card_insert_of_notMem no] at eq
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < T.card)
    obtain ⟨oj,b2⟩ := mem_filter.mp (t hj)
    have out := (mem_sdiff.mp oj).2
    have same := b1.trans b2.symm
    obtain ⟨ρ,hr⟩ := ih u ((erase_subset j T).trans t)
      (by rw [card_erase_of_mem hj];omega)
    let R := (S \ insert i U) ∪ T.erase j
    have inR : i ∉ R := by
      intro e
      rcases mem_union.mp e with a|a
      · exact (mem_sdiff.mp a).2 (mem_insert_self ..)
      · exact (mem_sdiff.mp (mem_filter.mp (t (mem_of_mem_erase a))).1).2 hi
    have jnR : j ∉ R := by simp [R,out]
    have pull : (S \ U) ∪ T.erase j = insert i R := by
      ext z
      by_cases ez : z = i <;> simp [R,ez,hi,no]
    have stable : R.image (ix (switch i j)) = R := by
      calc
        _ = R.image id := image_congr (fun _ he => switch_fixes same inR jnR _ he)
        _ = R := image_id
    refine ⟨switch i j * ρ,?_⟩
    rw [show ix (switch i j * ρ) = ix (switch i j) ∘ ix ρ from rfl,
      ← image_image,hr,pull,image_insert,stable,switch_at same]
    ext z
    by_cases ez : z = j <;> simp [R,ez,hj]

namespace Action
variable {n : ℕ} {S T U : Finset (Name n)} {i j : Name n} {π ρ : Γ n}
variable {α : Type} {A : Action n α} {x : α}

def names (A : Action n α) (x : α) := (A.least x).choose

theorem least_names (A : Action n α) (x : α) : A.Least (A.names x) x :=
  (A.least x).choose_spec

theorem Least.unique (a : A.Least S x) (b : A.Least T x)
    (small : S.card + S.card < n) : S = T := by
  have le := b.min _ a.supports
  exact Subset.antisymm (a.sub b.supports (by omega)) (b.sub a.supports (by omega))

theorem Least.images {r : ℕ} {b : Bool} (a : A.Least S x)
    (small : S.card + S.card < n) (enough : r ≤ (onSide S b).card) :
    (n-S.card).choose r ≤ (A.orbit ∅ x).card := by
  let Z := onSide (univ \ S) b
  have size : n-S.card ≤ Z.card := by
    let D := (univ : Finset (Fin n)).image (fun i => (b,i))
    have hd : D.card = n := by
      unfold D
      rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),card_univ,Fintype.card_fin]
    have sub : D \ S ⊆ Z := by
      intro i hi
      obtain ⟨he,ho⟩ := mem_sdiff.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      simp [Z,onSide,ho]
    have := card_sdiff_add_card_inter D S
    have := card_le_card (inter_subset_right (s₁ := D) (s₂ := S))
    have := card_le_card sub
    omega
  have pos : 0 < ((onSide S b).powersetCard r).card := by
    rw [card_powersetCard]
    exact Nat.choose_pos enough
  obtain ⟨U,hu⟩ := card_pos.mp pos
  obtain ⟨us,ue⟩ := mem_powersetCard.mp hu
  let f := fun y => (A.names y) \ S
  have sub : Z.powersetCard r ⊆ (A.orbit ∅ x).image f := by
    intro T hT
    obtain ⟨ht,he⟩ := mem_powersetCard.mp hT
    obtain ⟨π,hπ⟩ := relocate us ht (ue.trans he.symm)
    refine mem_image.mpr ⟨_,mem_orbit.mpr ⟨π,.empty _,rfl⟩,?_⟩
    have heq := (a.transport π).unique (A.least_names _) (by
      rw [card_image_of_injective S (ix_injective π)]
      exact small)
    unfold f
    rw [← heq,hπ]
    ext i
    have ho (hi : i ∈ T) : i ∉ S := (mem_sdiff.mp (mem_filter.mp (ht hi)).1).2
    by_cases hi : i ∈ T
    · simp [hi,ho hi]
    simp [hi]
    tauto
  exact (Nat.choose_le_choose r size).trans ((card_powersetCard r Z).symm.le.trans
    ((card_le_card sub).trans card_image_le))

end Action

end TensorFrontier.Hom.Sym
