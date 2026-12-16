import TensorFrontier.Fragments

/-! # Multiplication joins two fragments along their free names -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial Pattern
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {P : Pattern} {i j : Name n}

namespace Fragment
variable {D H : Fragment n}

theorem elim_map {V W Z I : Type} (f : W → Z) (a : I → Z) (g : V → W) (u : V ⊕ I) :
    Sum.elim f a (Sum.map g id u) = Sum.elim (f ∘ g) a u := by cases u <;> rfl

abbrev join (D H : Fragment n) : Fragment n where
  V := D.V ⊕ H.V
  E := D.E ⊕ H.E
  color := Sum.elim D.color H.color
  tip e b := Sum.elim (fun x => Sum.map Sum.inl id (D.tip x b))
                      (fun y => Sum.map Sum.inr id (H.tip y b)) e
  valid e b := by
    cases e with
    | inl x =>
      simp only [Sum.elim_inl,elim_map]
      exact D.valid x b
    | inr y =>
      simp only [Sum.elim_inr,elim_map]
      exact H.valid y b
  live := by
    rintro (v|w)
    · obtain ⟨e,b,h⟩ := D.live v
      exact ⟨.inl e,b,by simp [h]⟩
    · obtain ⟨e,b,h⟩ := H.live w
      exact ⟨.inr e,b,by simp [h]⟩

theorem join_value (D H : Fragment n) :
    (D.join H).term F = D.term F * H.term F := by
  let _ : DecidableEq (D.V ⊕ H.V) := fun a b => Classical.propDecidable (a = b)
  funext a
  rw [Pi.mul_apply,term,term,term,sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (M := R F n) (Equiv.sumArrowEquivProdArrow D.V H.V (Fin n)) _ _ ?_
  intro f
  erw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,elim_map]
  rfl

theorem Mentions.join_left (h : D.Mentions i) (H : Fragment n) :
    (D.join H).Mentions i := by
  obtain ⟨e,b,eq⟩ := h
  exact ⟨.inl e,b,by simp [join,eq]⟩

theorem Mentions.join_right (h : H.Mentions i) (D : Fragment n) :
    (D.join H).Mentions i := by
  obtain ⟨e,b,eq⟩ := h
  exact ⟨.inr e,b,by simp [join,eq]⟩

theorem Uses.join (d : D.Uses S) (h : H.Uses S) : (D.join H).Uses S := by
  rintro i ⟨e,b,eq⟩
  cases e with
  | inl x =>
    apply d
    exact ⟨x,b,by cases z : D.tip x b <;> simp_all [Fragment.join]⟩
  | inr y =>
    apply h
    exact ⟨y,b,by cases z : H.tip y b <;> simp_all [Fragment.join]⟩

variable {f : D.V ⊕ H.V → P.V} {a : Name n → P.V}

theorem Covers.left (c : (D.join H).Covers f a) : D.Covers (f ∘ Sum.inl) a := by
  intro v w adj
  obtain ⟨e,b,p,q⟩ := c (.inl v) w adj
  cases e with
  | inl x =>
    refine ⟨x,b,?_,?_⟩
    · cases z : D.tip x b <;> simp [join,z] at p
      simp [p]
    simpa only [join,Sum.elim_inl,elim_map] using q
  | inr y => cases z : H.tip y b <;> simp [join,z] at p

theorem Covers.right (c : (D.join H).Covers f a) : H.Covers (f ∘ Sum.inr) a := by
  intro v w adj
  obtain ⟨e,b,p,q⟩ := c (.inr v) w adj
  cases e with
  | inl x => cases z : D.tip x b <;> simp [join,z] at p
  | inr y =>
    refine ⟨y,b,?_,?_⟩
    · cases z : H.tip y b <;> simp [join,z] at p
      simp [p]
    simpa only [join,Sum.elim_inr,elim_map] using q

theorem Bounded.join (d : D.Bounded m k S) (h : H.Bounded m k S)
    (ok : m ≠ .abp ∨ IsEmpty H.V) : (D.join H).Bounded m k S := by
  refine ⟨d.uses.join h.uses,?_⟩
  intro P f a inj dis cov
  let A := univ.image (f ∘ Sum.inl : D.V → P.V)
  let B := univ.image (f ∘ Sum.inr : H.V → P.V)
  have eq : univ.image f = A ∪ B := by
    ext v
    simp [A,B]
  rw [eq] at dis ⊢
  have l : P.Plan m k A := d.plan _ a (inj.comp Sum.inl_injective)
    (fun i hi e => dis _ (hi.join_left _) (mem_union_left _ e)) cov.left
  have r : P.Plan m k B := h.plan _ a (inj.comp Sum.inr_injective)
    (fun i hi e => dis _ (hi.join_right _) (mem_union_right _ e)) cov.right
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · have sep : Disjoint A B := by
        rw [disjoint_left]
        intro v va vb
        obtain ⟨x,_,rfl⟩ := mem_image.mp va
        obtain ⟨y,_,he⟩ := mem_image.mp vb
        exact Sum.inr_ne_inl (inj he)
      have no : m ≠ .abp := ok.resolve_right (fun empty => by
        let _ := empty
        simp [B] at hb)
      refine .split no ha hb ⟨sep,?_⟩ l r
      intro x hx y hy e
      rcases cov.left.neighbor hx e with z|z
      · exact disjoint_left.mp sep z hy
      obtain ⟨i,hi,rfl⟩ := z
      exact dis _ (hi.join_left _) (mem_union_right _ hy)
    rwa [not_nonempty_iff_eq_empty.mp hb,union_empty]
  rwa [not_nonempty_iff_eq_empty.mp ha,empty_union]

end Fragment

end TensorFrontier.Hom.Sym
