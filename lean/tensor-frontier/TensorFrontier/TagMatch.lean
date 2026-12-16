import TensorFrontier.Pattern

/-! # Recovering a pattern from one injective tag monomial -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern

private theorem match_side {A B U E D : Type} [Fintype A] [Fintype B]
    {x : A → U} {y : B → U} {l : E → A} {r : D → B}
    (hl : Function.Surjective l) (hr : Function.Surjective r)
    (hx : Function.Injective x) (z : E ≃ D) (same : ∀ e, x (l e) = y (r (z e))) :
    Fintype.card A ≤ Fintype.card B ∧
      (Fintype.card B ≤ Fintype.card A → ∃ w : A ≃ B, ∀ e, w (l e) = r (z e)) := by
  have ex (b : B) : ∃ a, x a = y b := by
    obtain ⟨d,rfl⟩ := hr b
    exact ⟨_,by simpa using same (z.symm d)⟩
  choose g hg using ex
  have inverse (e) : g (r (z e)) = l e := hx ((hg _).trans (same e).symm)
  have onto : Function.Surjective g := by
    intro a
    obtain ⟨e,rfl⟩ := hl a
    exact ⟨_,inverse e⟩
  have h := Fintype.card_le_of_surjective g onto
  refine ⟨h,fun k => ?_⟩
  let b := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨onto,le_antisymm k h⟩)
  exact ⟨b.symm,fun e => b.symm_apply_eq.mpr (inverse e).symm⟩

theorem compare {G H : Pattern} {A B : Type} {x : G.L → A} {y : G.R → B}
    {x' : H.L → A} {y' : H.R → B}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (e : G.tags x y = H.tags x' y') :
    G.l ≤ H.l ∧ G.r ≤ H.r ∧ (H.l ≤ G.l → H.r ≤ G.r → G.Iso H) := by
  obtain ⟨z,he⟩ := match_tally e
  obtain ⟨h₁,m₁⟩ := match_side G.left_surj H.left_surj hx z (y := x')
    (fun a => congrArg Prod.fst (he a))
  obtain ⟨h₂,m₂⟩ := match_side G.right_surj H.right_surj hy z (y := y')
    (fun a => congrArg Prod.snd (he a))
  refine ⟨h₁,h₂,fun u v => ?_⟩
  obtain ⟨a,ha⟩ := m₁ u
  obtain ⟨b,hb⟩ := m₂ v
  exact ⟨a,b,z,ha,hb⟩

variable (G : Pattern) {B : Type}

def vector (y : G.R → B) (i : G.L) (b : B) := G.tags id y (i,b)

theorem vector_ne (y : G.R → B) (i : G.L) : ∃ b, 0 < G.vector y i b := by
  obtain ⟨e,rfl⟩ := G.left_surj i
  exact ⟨y (G.right e),(tally_pos _ _).mpr ⟨e,rfl⟩⟩

/-- A permutation of row vectors retains every column coordinate. -/
theorem compare_rows {H : Pattern} {y : G.R → B} {y' : H.R → B}
    (hy : Function.Injective y) (e : G.L ≃ H.L)
    (same : ∀ i, G.vector y i = H.vector y' (e i)) :
    G.r ≤ H.r ∧ (H.r ≤ G.r → G.Iso H) := by
  have eq : G.tags id y = H.tags e.symm y' := by
    funext p
    obtain ⟨i,b⟩ := p
    rw [show G.tags id y (i,b) = _ from congrFun (same i) b]
    change H.tags id y' (e i,b) = H.tags e.symm y' (i,b)
    simp only [tags,tally_filter,key,Prod.mk.injEq,id_eq,e.symm_apply_eq]
  obtain ⟨_,h,k⟩ := compare Function.injective_id hy eq
  exact ⟨h,k (Fintype.card_congr e).ge⟩

end Pattern
end TensorFrontier.Hom
