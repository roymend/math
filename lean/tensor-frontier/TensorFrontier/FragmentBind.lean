import TensorFrontier.Fragments

/-! # Binding an index that occurs in a term -/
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

def closeTip {V : Type} (i : Name n) : V ⊕ Name n → Option V ⊕ Name n
  | .inl v => .inl (some v)
  | .inr j => if j = i then .inl none else .inr j

theorem elim_close {V Z : Type} (i : Name n) (f : Option V → Z) (a : Name n → Z)
    (u : V ⊕ Name n) :
    Sum.elim f a (closeTip i u) = Sum.elim (f ∘ some) (Function.update a i (f none)) u := by
  cases u with
  | inl => rfl
  | inr j => by_cases eq : j = i <;> simp [eq,closeTip]

abbrev bind (D : Fragment n) (i : Name n) (p : D.Mentions i) : Fragment n where
  V := Option D.V
  E := D.E
  color := fun v => v.elim i.1 D.color
  tip e b := closeTip i (D.tip e b)
  valid e b := by
    have h := D.valid e b
    cases z : D.tip e b with
    | inl v => simpa [z,closeTip] using h
    | inr j =>
      by_cases hj : j = i <;> simp [z,hj,closeTip] at h ⊢ <;> exact h
  live := by
    intro v
    cases v with
    | none =>
      obtain ⟨e,b,h⟩ := p
      exact ⟨e,b,by simp [h,closeTip]⟩
    | some v =>
      obtain ⟨e,b,h⟩ := D.live v
      exact ⟨e,b,by simp [h,closeTip]⟩

theorem bind_value (p : D.Mentions i) :
    (D.bind i p).term F = collect i (D.term F) := by
  let _ : DecidableEq (Option D.V) := fun a b => Classical.propDecidable (a = b)
  funext a
  unfold term collect
  let e : (Option D.V → Fin n) ≃ Fin n × (D.V → Fin n) := Equiv.piOptionEquivProd
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (M := R F n) e _ _ ?_
  intro f
  simp only [bind,elim_close]
  rfl

theorem mentioned_bind (p : D.Mentions i) :
    (D.bind i p).Mentions j ↔ D.Mentions j ∧ j ≠ i := by
  constructor
  · rintro ⟨e,b,h⟩
    cases z : D.tip e b with
    | inl v => simp [bind,closeTip,z] at h
    | inr t =>
      by_cases eq : t = i
      · simp [bind,closeTip,z,eq] at h
      have tj : t = j := by simpa [bind,closeTip,z,eq] using h
      subst t
      exact ⟨⟨e,b,z⟩,eq⟩
  · rintro ⟨⟨e,b,h⟩,ne⟩
    exact ⟨e,b,by simp [bind,closeTip,h,ne]⟩

theorem Covers.open_name {p : D.Mentions i} {f : Option D.V → P.V} {a : Name n → P.V}
    (cov : (D.bind i p).Covers f a) :
    D.Covers (f ∘ some) (Function.update a i (f none)) := by
  intro v w adj
  obtain ⟨e,b,h,z⟩ := cov (some v) w adj
  refine ⟨e,b,?_,?_⟩
  · cases q : D.tip e b with
    | inl t =>
      simp [bind,closeTip,q] at h
      simp [h]
    | inr j => by_cases eq : j = i <;> simp [bind,closeTip,q,eq] at h
  simpa only [bind,elim_close] using z

theorem Bounded.bind (h : D.Bounded m (if m = .formula then k-1 else k) (insert i S))
    (p : D.Mentions i) (pos : m = .formula → 0 < k)
    (bd : m ≠ .formula → S.card ≤ k) : (D.bind i p).Bounded m k S := by
  have u : (D.bind i p).Uses S := by
    intro j hj
    obtain ⟨a,b⟩ := (mentioned_bind p).mp hj
    exact (mem_insert.mp (h.uses j a)).resolve_left b
  refine ⟨u,?_⟩
  intro P f a inj dis cov
  have eq : univ.image f = insert (f none) (univ.image (f ∘ some)) := by
    ext v
    simp [Option.exists,eq_comm]
  have miss : f none ∉ univ.image (f ∘ some) := by
    intro mem
    obtain ⟨v,_,e⟩ := mem_image.mp mem
    exact Option.some_ne_none v (inj e)
  have b : (boundary (univ.image f)).card ≤ S.card := cov.boundary_le u
  rw [eq] at b ⊢
  apply Plan.remove miss pos (fun e => b.trans (bd e))
  apply h.plan _ _ (inj.comp (Option.some_injective _)) _ cov.open_name
  intro j hj
  by_cases e : j = i
  · rw [e,Function.update_self]
    exact miss
  rw [Function.update_of_ne e]
  intro mem
  apply dis j ((mentioned_bind p).mpr ⟨hj,e⟩)
  rw [eq]
  exact mem_insert_of_mem mem

end Fragment

end TensorFrontier.Hom.Sym
