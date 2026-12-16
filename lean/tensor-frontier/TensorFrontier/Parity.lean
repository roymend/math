import TensorFrontier.Relabel
import TensorFrontier.Hubs

/-!
# Conservation of arbitrary labels along a wire

The interior sum vanishes in every abelian monoid of exponent two.
We apply this both to table coordinates and to indicators of vertex cuts.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

namespace Net.Flow
variable {S : Net} {P : Pattern} {A : Type} [AddCommMonoid A]
  (f : P.V → A) (r : P.V → S.Role) (a : S.Act P)

def flagValue (e : S.E) (i : P.Flag) : A :=
  if a i.1 = some e then f (P.endpoint i) else 0

def interior (e : S.E) (i : P.Flag) : A :=
  if a i.1 = some e ∧ r (P.endpoint i) = .inner e then
    f (P.endpoint i) else 0

def attachment (p : S.Port) (i : P.Flag) : A :=
  if a i.1 = some p.1 ∧ r (P.endpoint i) = .hub (S.owner p) then
    f (P.endpoint i) else 0

variable (h : Flow r a)
include h

theorem endpoints (e : S.E) (i : P.Flag) :
    flagValue f a e i =
      interior f r a e i + attachment f r a (e,false) i + attachment f r a (e,true) i := by
  by_cases he : a i.1 = some e
  · have ht : r (P.endpoint i) = .inner e ∨
        ∃ b, r (P.endpoint i) = .hub (S.owner (e,b)) := h.valid i e he
    have neq := S.G.loopless e
    rcases ht with hi | ⟨(_|_),hi⟩ <;>
      simp only [flagValue,interior,attachment,he,hi,eq_self, and_true,true_and, Role.hub.injEq,
        ite_true] <;> simp [neq,Ne.symm neq]
  · simp [flagValue,interior,attachment,he]

theorem end_sum (p : S.Port) :
    ∑ i, attachment f r a p i = f (h.hub (S.owner p)) := by
  have test (i : P.Flag) :
      (a i.1 = some p.1 ∧ r (P.endpoint i) = .hub (S.owner p)) ↔
      i = h.atPort p := h.identified p i
  simp only [attachment,test,sum_ite_eq',mem_univ,ite_true,h.site]

theorem interior_sum (xor : ∀ t : A, t+t=0) (e : S.E) : ∑ i, interior f r a e i = 0 := by
  rw [active_sum a _ (fun i hi => by simp [interior,hi])]
  apply sum_eq_zero
  intro v _
  by_cases hr : r v = .inner e
  · have eq (i : P.Flag) (hi : i ∈ active a v) :
        interior f r a e i = f v := by
      obtain ⟨he,ha⟩ := active_iff.mp hi
      obtain ⟨f,hf⟩ := Option.ne_none_iff_exists'.mp ha
      have ht := h.valid i f hf
      simp [he,hr] at ht
      simp [interior,he,hr,hf,ht.symm]
    rw [sum_congr rfl eq,sum_const]
    obtain ⟨n,hn⟩ := h.inner_even (v := v) (e := e) hr
    rw [hn,add_smul, xor]
  · apply sum_eq_zero
    intro i hi
    simp [interior,(active_iff.mp hi).1,hr]

theorem flag_sum (xor : ∀ t : A, t+t=0) (e : S.E) :
    ∑ i, flagValue f a e i =
      f (h.hub (S.G.left e)) + f (h.hub (S.G.right e)) := by
  simp_rw [endpoints f r a h]
  rw [sum_add_distrib,sum_add_distrib,interior_sum f r a h xor,zero_add,
    end_sum f r a h,end_sum f r a h]
  rfl

end Net.Flow
end TensorFrontier.Hom
