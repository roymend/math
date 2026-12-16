import TensorFrontier.Colors

/-! # The change vector and translation invariance -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)


abbrev Stamp := Option D.Diff
abbrev Hist := D.Stamp → ℕ

def record (c d : D.Base) : Option D.S.E → D.Stamp
  | none => none
  | some e => some (e,D.showAt e c + D.showAt e d)

def changeAt (e : D.S.E) : D.Stamp → D.A
  | none => 0
  | some z => if z.1 = e then z.2 else 0

def delta (w : D.Hist) (e : D.S.E) : D.A := ∑ j, w j • D.changeAt e j

variable {P : Pattern}

def ink (x : P.V → D.Base) (a : D.S.Act P) (i : P.E) :=
  D.record (x (.inl (P.left i))) (x (.inr (P.right i))) (a i)

def hist (x : P.V → D.Base) (a : D.S.Act P) : D.Hist := tally (D.ink x a)

theorem hist_shift (g : D.Shifts) (x : P.V → D.Base) (a : D.S.Act P)
    (hv : Valid (D.roles x) a) : D.hist (D.shift g ∘ x) a = D.hist x a := by
  have eq : D.ink (D.shift g ∘ x) a = D.ink x a := by
    funext i
    have l : D.S.allowed (D.role (x (.inl (P.left i)))) (a i) := hv (i,false)
    have r : D.S.allowed (D.role (x (.inr (P.right i)))) (a i) := hv (i,true)
    simp only [ink,Function.comp_apply]
    cases ho : a i with
    | none => rfl
    | some e =>
      rw [ho] at l r
      simp only [record,D.show_shift _ _ e l,D.show_shift _ _ e r]
      rw [add_add_add_comm,D.xor,add_zero]
  exact congrArg tally eq

theorem values_shift (g : D.Shifts) (x : P.V → D.Base) (a : D.S.Act P)
    (h : Flow (D.roles x) a) (h' : Flow (D.roles (D.shift g ∘ x)) a) :
    D.portValues (D.shift g ∘ x) a h' = fun p => D.portValues x a h p + g p.1 := by
  have he (u : D.S.V) : h'.hub u = h.hub u := by
    have hr := h'.role_hub u
    have hu := h'.hub_used u
    exact h.active_hub hu ((D.shift_role g (x (h'.hub u))).symm.trans hr)
  funext p
  simp only [portValues,he,Function.comp_apply]
  apply D.show_shift
  intro e ho
  have eq := Option.some.inj ho
  subst e
  exact Or.inr ⟨p.2,h.role_hub (D.S.owner p)⟩

def atFlag (x : P.V → D.Base) (a : D.S.Act P) (e : D.S.E) (i : P.Flag) :=
  if a i.1 = some e then D.showAt e (x (P.endpoint i)) else 0

theorem delta_flags (x : P.V → D.Base) (a : D.S.Act P) (e : D.S.E) :
    D.delta (D.hist x a) e = ∑ i, D.atFlag x a e i := by
  rw [delta,hist,← sum_tally,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,add_comm]
  simp only [ink,atFlag,Pattern.left_flag,Pattern.right_flag]
  cases a i with
  | none => simp [record,changeAt]
  | some f =>
    by_cases h : f = e
    · simp [h,record,changeAt]
    · simp [h,record,changeAt]

end Kit
end TensorFrontier.Hom
