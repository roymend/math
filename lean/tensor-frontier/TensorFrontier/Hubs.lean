import TensorFrontier.Roles

/-!
# Each surviving hub belongs to a single vertex

There is one mark per port in the entire assignment. Even sign
exponents force all the marks belonging to a hub to be at the same
pattern vertex, even when many vertices receive the same color.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

namespace Net
variable {S : Net} {P : Pattern} {r : P.V → S.Role} {a : S.Act P}


def carrying (r : P.V → S.Role) (a : S.Act P) (p : S.Port) : Finset P.Flag :=
  univ.filter (fun i => a i.1 = some p.1 ∧ r (P.endpoint i) = .hub (S.owner p))

theorem card_carrying (r : P.V → S.Role) (a : S.Act P) (p : S.Port) :
    (carrying r a p).card = marks r a p := by
  rw [carrying,card_filter]
  rfl

namespace Flow

variable (h : Flow r a)
include h

theorem unique_port (p : S.Port) : ∃ i, carrying r a p = {i} :=
  card_eq_one.mp ((card_carrying r a p).trans (h.once p))

def atPort (h : Flow r a) (p : S.Port) : P.Flag := (h.unique_port p).choose

theorem identified (p : S.Port) (i : P.Flag) :
    (a i.1 = some p.1 ∧ r (P.endpoint i) = .hub (S.owner p)) ↔ i = h.atPort p := by
  have hi := (h.unique_port p).choose_spec
  change carrying r a p = {h.atPort p} at hi
  simpa [carrying] using (Iff.of_eq (congrArg (i ∈ ·) hi))

theorem label (p : S.Port) : a (h.atPort p).1 = some p.1 :=
  ((h.identified p _).mpr rfl).1

theorem is_hub (p : S.Port) : r (P.endpoint (h.atPort p)) = .hub (S.owner p) :=
  ((h.identified p _).mpr rfl).2

theorem local_eq (v : P.V) (p : S.Port) :
    localMarks r a v p = if P.endpoint (h.atPort p) = v then 1 else 0 := by
  have eq (i : P.Flag) (hi : i ∈ active a v) :
      S.mark (r v) (a i.1) p = if i = h.atPort p then 1 else 0 := by
    simp only [← (active_iff.mp hi).1, mark, h.identified p i]
  rw [localMarks,sum_congr rfl eq]
  have test : h.atPort p ∈ active a v ↔ P.endpoint (h.atPort p) = v := by
    rw [active_iff,h.label]
    simp
  simp [test]

def hub (h : Flow r a) (u : S.V) : P.V := P.endpoint (h.atPort (S.pick u))

theorem role_hub (u : S.V) : r (h.hub u) = .hub u := by
  rw [hub,h.is_hub,owner_pick]

theorem site (p : S.Port) : P.endpoint (h.atPort p) = h.hub (S.owner p) := by
  let v := P.endpoint (h.atPort p)
  have hr : r v = .hub (S.owner p) := h.is_hub p
  have even := h.balance v (some p)
  have he : Even (localMarks r a v p + localMarks r a v (S.pick (S.owner p))) := by
    simp only [hr,charge, ↓reduceIte, sum_add_distrib] at even
    simp only [localMarks,hr]
    exact even
  rw [h.local_eq,h.local_eq,ite_eq_left (show P.endpoint _ = v from rfl)] at he
  by_contra ne
  have bad : P.endpoint (h.atPort (S.pick (S.owner p))) ≠ v := Ne.symm ne
  rw [ite_eq_right bad,add_zero] at he
  exact (show ¬Even (1:ℕ) by decide) he

theorem hub_used (u : S.V) : h.hub u ∈ used a :=
  used_of (i := h.atPort (S.pick u)) (by rw [h.label]; simp)

theorem active_hub {v : P.V} {u : S.V} (hv : v ∈ used a) (he : r v = .hub u) :
    v = h.hub u := by
  obtain ⟨i,hi⟩ := used_iff.mp hv
  obtain ⟨hin,ha⟩ := active_iff.mp hi
  obtain ⟨e,ho⟩ := Option.ne_none_iff_exists'.mp ha
  have hr := h.valid i e ho
  rw [hin,he] at hr
  rcases hr with no | ⟨b,hb⟩
  · contradiction
  have ueq : u = S.owner (e,b) := Role.hub.inj hb
  subst u
  have his := (h.identified (e,b) i).mp ⟨ho,hin.symm ▸ he⟩
  rw [← hin,his,h.site]

theorem no_plain {v : P.V} (hv : v ∈ used a) : r v ≠ .plain := by
  intro he
  obtain ⟨i,hi⟩ := used_iff.mp hv
  obtain ⟨hin,ha⟩ := active_iff.mp hi
  obtain ⟨e,ho⟩ := Option.ne_none_iff_exists'.mp ha
  have hr := h.valid i e ho
  simp [hin,he] at hr

theorem inner_even {v : P.V} {e : S.E} (hr : r v = .inner e) :
    Even (active a v).card := by
  have eq (i : P.Flag) (hi : i ∈ active a v) :
      S.charge (r v) (a i.1) none = 1 := by
    rw [hr]
    exact ite_eq_right (active_iff.mp hi).2
  have hh := h.balance v none
  rw [sum_congr rfl eq] at hh
  simpa using hh

end Flow
end Net
end TensorFrontier.Hom
