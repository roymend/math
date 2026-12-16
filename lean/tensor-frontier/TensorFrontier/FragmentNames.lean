import TensorFrontier.Fragments

/-! # Renaming, merging and dropping unused indices -/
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

variable {e : Name n → Name n}

abbrev relabel (D : Fragment n) (e : Name n → Name n) (s : ∀ i, (e i).1 = i.1) : Fragment n where
  V := D.V
  E := D.E
  color := D.color
  tip x b := Sum.map id e (D.tip x b)
  valid x b := by
    have h := D.valid x b
    cases z : D.tip x b <;> simp [z,s] at h ⊢ <;> exact h
  live v := by
    obtain ⟨x,b,h⟩ := D.live v
    exact ⟨x,b,by simp [h]⟩

theorem elim_relabel {V Z : Type} (f : V → Z) (a : Name n → Z) (u : V ⊕ Name n) :
    Sum.elim f a (Sum.map id e u) = Sum.elim f (a ∘ e) u := by cases u <;> rfl

theorem relabel_value (s : ∀ i, (e i).1 = i.1) :
    (D.relabel e s).term F = fun a => D.term F (a ∘ e) := by
  funext a
  simp only [term,relabel,elim_relabel]

theorem Bounded.relabel (h : D.Bounded m k S) (s : ∀ i, (e i).1 = i.1)
    (sub : ∀ i ∈ S, e i ∈ T) : (D.relabel e s).Bounded m k T := by
  constructor
  · rintro i ⟨x,b,p⟩
    cases z : D.tip x b with
    | inl v => simp [Fragment.relabel,z] at p
    | inr j =>
      have eq : e j = i := by simpa [Fragment.relabel,z] using p
      exact eq ▸ sub j (h.uses j ⟨x,b,z⟩)
  intro P f a inj dis cov
  refine h.plan f (a ∘ e) inj ?_ ?_
  · rintro j ⟨x,b,p⟩
    exact dis _ ⟨x,b,by simp [Fragment.relabel,p]⟩
  intro v w adj
  obtain ⟨x,b,p,q⟩ := cov v w adj
  refine ⟨x,b,?_,?_⟩
  · cases z : D.tip x b <;> simp [Fragment.relabel,z] at p
    simp [p]
  simpa only [Fragment.relabel,elim_relabel] using q

theorem Bounded.unused (h : D.Bounded m k (insert i S)) (no : ¬D.Mentions i) :
    D.Bounded m k S := by
  refine ⟨?_,h.plan⟩
  intro j hj
  exact (mem_insert.mp (h.uses _ hj)).resolve_left (by rintro rfl;exact no hj)

theorem unused_value (no : ¬D.Mentions i) :
    collect i (D.term F) = fun a => C (n:F) * D.term F a := by
  funext a
  have h (z : Fin n) : D.term F (Function.update a i z) = D.term F a := by
    apply sum_congr rfl
    intro f _
    apply prod_congr rfl
    intro x _
    have e (b) : Sum.elim f (Function.update a i z) (D.tip x b) =
        Sum.elim f a (D.tip x b) := by
      cases p : D.tip x b with
      | inl v => rfl
      | inr j =>
        have ne : j ≠ i := by rintro rfl; exact no ⟨x,b,p⟩
        simp [ne]
    rw [e,e]
  simp [collect,h,nsmul_eq_mul]

end Fragment

end TensorFrontier.Hom.Sym
