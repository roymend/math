import TensorFrontier.Events

/-! # Lifting a flow to colors, with and without distinctness -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)


def ofRole (r : D.S.Role) (ordinary : Fin D.ordinary) (pair : D.A × Fin D.serial) : D.Base :=
  match r with
  | .plain => .inl ordinary
  | .hub u => .inr (.inl ⟨u,fun _ => 0⟩)
  | .inner e => .inr (.inr (e,pair))

@[simp] theorem role_ofRole (r : D.S.Role) (o : Fin D.ordinary) (p : D.A × Fin D.serial) :
    D.role (D.ofRole r o p) = r := by cases r <;> rfl

variable {P : Pattern} {a : D.S.Act P} {r : P.V → D.S.Role}

/-- No injectivity is required when we also have a separator matrix. -/
theorem event_of_flow (h : Flow r a) (ho : 0 < D.ordinary) (hs : 0 < D.serial) :
    Nonempty (D.Event P (steps a)) := by
  let x (v : P.V) := D.ofRole (r v) ⟨0,ho⟩ (0,⟨0,hs⟩)
  have eq : D.roles x = r := funext fun i => D.role_ofRole _ _ _
  exact ⟨⟨(x,a),by
    change Flow (D.roles x) a ∧ steps a = steps a
    rw [eq]
    exact ⟨h,rfl⟩⟩⟩

private def encodeUsed (_h : Flow r a) (o : P.V → Fin D.ordinary)
    (f : used a ↪ D.A × Fin D.serial) (v : P.V) : D.Base :=
  if hv : v ∈ used a then D.ofRole (r v) (o v) (f ⟨v,hv⟩) else .inl (o v)

private theorem encode_inj (h : Flow r a) (o : P.V → Fin D.ordinary)
    (f : used a ↪ D.A × Fin D.serial) (v w : P.V)
    (same : o v = o w → v = w) (eq : D.encodeUsed h o f v = D.encodeUsed h o f w) :
    v = w := by
  have plain (j : P.V) (hj : j ∈ used a) : D.role (D.encodeUsed h o f j) = r j := by
    simp [encodeUsed,hj]
  by_cases hv : v ∈ used a
  · by_cases hw : w ∈ used a
    · have sameR := (plain v hv).symm.trans ((congrArg D.role eq).trans (plain w hw))
      cases he : r w with
      | plain => exact (h.no_plain hw he).elim
      | hub u =>
        exact (h.active_hub hv (sameR.trans he)).trans (h.active_hub hw he).symm
      | inner e =>
        rw [encodeUsed,encodeUsed,dite_eq_left hv,dite_eq_left hw,sameR,he] at eq
        apply congrArg (fun j : used a => j.val)
          (f.injective (show f ⟨v,hv⟩ = f ⟨w,hw⟩ by simpa [ofRole] using eq))
    · exact (h.no_plain hv ((plain v hv).symm.trans (by rw [eq]; simp [encodeUsed,hw,role]))).elim
  · by_cases hw : w ∈ used a
    · exact (h.no_plain hw ((plain w hw).symm.trans (by rw [← eq]; simp [encodeUsed,hv,role]))).elim
    · exact same (by simpa [encodeUsed,hv,hw] using eq)

theorem inject_event (h : Flow r a) (left : P.l ≤ D.ordinary) (right : P.r ≤ D.ordinary)
    (size : 2 * steps a ≤ D.q * D.serial) :
    ∃ p : D.Event P (steps a),
      Function.Injective (fun i => p.val.1 (.inl i)) ∧
      Function.Injective (fun i => p.val.1 (.inr i)) := by
  let l := (Fintype.equivFin P.L).toEmbedding.trans (Fin.castLEEmb left)
  let b := (Fintype.equivFin P.R).toEmbedding.trans (Fin.castLEEmb right)
  let o : P.V → Fin D.ordinary := Sum.elim l b
  have small : Fintype.card (used a) ≤ Fintype.card (D.A × Fin D.serial) := by
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin]
    exact (used_le a).trans size
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le small)
  let x := D.encodeUsed h o f
  have flow : Flow (D.roles x) a := h.change (fun v hv => by
    change D.role (D.encodeUsed h o f v) = _
    simp [encodeUsed,hv])
  refine ⟨⟨(x,a),flow,rfl⟩,fun i j e => ?_,fun i j e => ?_⟩
  · exact Sum.inl.inj (D.encode_inj h o f (.inl i) (.inl j)
      (fun h => congrArg Sum.inl (l.injective h)) e)
  · exact Sum.inr.inj (D.encode_inj h o f (.inr i) (.inr j)
      (fun h => congrArg Sum.inr (b.injective h)) e)

end Kit
end TensorFrontier.Hom
