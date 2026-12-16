import TensorFrontier.Strands

/-! # A subdivision supplies an eligible assignment -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

namespace Net
variable {S : Net} {P : Pattern} {r : P.V → S.Role} {a : S.Act P}

namespace Layout
variable (R : Layout S P)

def rule (v : P.V) : S.Role → Prop
  | .plain => v ∉ Set.range R.root ∧ ∀ e, P.hits (R.strand e) v = 0
  | .hub u => v = R.root u
  | .inner e => v ∉ Set.range R.root ∧
      ∀ f, P.hits (R.strand f) v = if f=e then 2 else 0

theorem colorable (v : P.V) : ∃ c, R.rule v c := by
  by_cases hv : v ∈ Set.range R.root
  · obtain ⟨u,rfl⟩ := hv
    exact ⟨.hub u,rfl⟩
  · rcases R.elsewhere v hv with h|⟨e,h⟩
    · exact ⟨.plain,hv,h⟩
    · exact ⟨.inner e,hv,h⟩

def color (v : P.V) := (R.colorable v).choose

theorem assigned {v : P.V} {c} (h : R.color v = c) : R.rule v c :=
  h ▸ (R.colorable v).choose_spec

theorem hub_iff (v : P.V) (u : S.V) : R.color v = .hub u ↔ v = R.root u := by
  refine ⟨R.assigned,fun hv => ?_⟩
  have mem : v ∈ Set.range R.root := ⟨u,hv.symm⟩
  cases h : R.color v with
  | plain => exact ((R.assigned h).1 mem).elim
  | inner e => exact ((R.assigned h).1 mem).elim
  | hub w => exact congrArg Role.hub (R.root.injective ((R.assigned h).symm.trans hv))

theorem validity : Valid R.color R.act := by
  intro i e he
  have hit := R.hit i he
  cases h : R.color (P.endpoint i) with
  | plain => exact (hit.ne' ((R.assigned h).2 e)).elim
  | inner f =>
    rw [(R.assigned h).2 e] at hit
    by_cases eq : e = f
    · exact Or.inl (congrArg Role.inner eq.symm)
    · simp [eq] at hit
  | hub u =>
    rw [(R.hub_iff _ _).mp h,R.at_root] at hit
    have inc : S.meets u e := by by_contra no; simp [no] at hit
    rcases inc with l | r
    · exact Or.inr ⟨false,congrArg Role.hub l.symm⟩
    · exact Or.inr ⟨true,congrArg Role.hub r.symm⟩

theorem local_one (p : S.Port) :
    ∑ i ∈ active R.act (R.root (S.owner p)),
      S.mark (.hub (S.owner p)) (R.act i.1) p = 1 := by
  have inc : S.meets (S.owner p) p.1 := by
    rcases p with ⟨e,b⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  simpa only [mark,and_true,R.at_root,ite_eq_left inc] using R.count (R.root (S.owner p)) p.1

theorem once (p : S.Port) : marks R.color R.act p = 1 := by
  rw [marks,← R.local_one p]
  simp only [active,sum_filter,mark,R.hub_iff,and_true]
  apply sum_congr rfl
  intro i _
  by_cases hi : R.act i.1 = some p.1
  · simp [hi]
  · simp [hi]

theorem parity : Balanced R.color R.act := by
  intro v k
  cases h : R.color v with
  | plain => simp [charge]
  | inner e =>
    cases k with
    | some p => simp [charge]
    | none =>
      have e2 : (active R.act v).card = 2 := by
        rw [R.active_degree,degree]
        simp [(R.assigned h).2]
      have charge_one (i : P.Flag) (hi : i ∈ active R.act v) :
          S.charge (.inner e) (R.act i.1) none = 1 := ite_eq_right (active_iff.mp hi).2
      rw [sum_congr rfl charge_one,sum_const,smul_eq_mul,mul_one,e2]
      exact even_two
  | hub u =>
    have hr : v = R.root u := R.assigned h
    subst v
    cases k with
    | none => simp [charge]
    | some p =>
      by_cases he : S.owner p = u
      · have hp := R.local_one p
        have hq := R.local_one (S.pick u)
        rw [he] at hp
        rw [owner_pick] at hq
        simp only [charge,he,↓reduceIte,sum_add_distrib,hp,hq]
        exact Even.add_self 1
      · simp [charge,he]

theorem good : Flow R.color R.act := ⟨R.validity,R.once,R.parity⟩

theorem eligible {B : ℕ} (hB : R.size ≤ B) : Eligible S P B :=
  ⟨R.act,R.color,R.steps_eq.trans_le hB,R.good⟩

end Layout
end Net
end TensorFrontier.Hom
