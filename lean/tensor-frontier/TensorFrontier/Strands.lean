import TensorFrontier.Touch
import TensorFrontier.Tallies
import TensorFrontier.Hubs
import TensorFrontier.Relabel

/-!
# Subdivision incidences

For a graph subdivision, retain just the edges on each strand, the
images of its original vertices, and the incidence counts. Isolated
cycles are harmless for this implication.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

namespace Net
variable {S : Net} {P : Pattern} {r : P.V → S.Role} {a : S.Act P}

def meets (S : Net) (u : S.V) (e : S.E) := S.G.left e = u ∨ S.G.right e = u

structure Layout (S : Net) (P : Pattern) where
  strand : S.E → Finset P.E
  apart : ∀ e f, e ≠ f → Disjoint (strand e) (strand f)
  root : S.V ↪ P.V
  at_root : ∀ u e, P.hits (strand e) (root u) = if S.meets u e then 1 else 0
  elsewhere : ∀ v, v ∉ Set.range root →
    (∀ e, P.hits (strand e) v = 0) ∨
      ∃ e, ∀ f, P.hits (strand f) v = if f=e then 2 else 0

namespace Layout
variable (R : Layout S P)

def degree (v : P.V) := ∑ e, P.hits (R.strand e) v

def size := ∑ e, (R.strand e).card

theorem left_sum : ∑ x, R.degree (.inl x) = R.size := by
  unfold degree
  rw [sum_comm]
  exact sum_congr rfl fun e _ => Pattern.total_left _

theorem right_sum : ∑ y, R.degree (.inr y) = R.size := by
  unfold degree
  rw [sum_comm]
  exact sum_congr rfl fun e _ => Pattern.total_right _

theorem degree_le (v : P.V) : R.degree v ≤ 3 := by
  by_cases hv : v ∈ Set.range R.root
  · obtain ⟨u,rfl⟩ := hv
    apply le_trans _ (S.regular.degree u)
    rw [degree]
    simp_rw [R.at_root]
    rw [← card_filter]
    rw [← Fintype.card_subtype]
    exact le_of_eq (Fintype.card_congr (Equiv.refl _))
  · rcases R.elsewhere v hv with h | ⟨e,h⟩ <;> simp [degree,h]

def act : S.Act P := fun i =>
  if h : ∃ e, i ∈ R.strand e then some h.choose else none

theorem on_iff (i : P.E) (e : S.E) : R.act i = some e ↔ i ∈ R.strand e := by
  unfold act
  split
  · rename_i h
    rw [Option.some.injEq]
    refine ⟨fun eq => eq ▸ h.choose_spec,fun hi => ?_⟩
    by_contra ne
    exact disjoint_left.mp (R.apart _ _ ne) h.choose_spec hi
  · rename_i no
    exact iff_of_false (by simp) (fun hi => no ⟨_,hi⟩)

theorem steps_eq : steps R.act = R.size := by
  have h (i : P.E) :
      (if R.act i ≠ none then 1 else 0 : ℕ) = ∑ e, if R.act i = some e then 1 else 0 := by
    cases R.act i <;> simp
  rw [steps,card_filter]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← card_filter]
  exact congrArg card (show (univ.filter fun i => R.act i = some e) = R.strand e by
    ext; simp [R.on_iff])

theorem count (v : P.V) (e : S.E) :
    ∑ i ∈ active R.act v, (if R.act i.1 = some e then 1 else 0 : ℕ) =
      P.hits (R.strand e) v := by
  rw [active,sum_filter,Fintype.sum_prod_type,Pattern.hits]
  have eq : R.strand e = univ.filter (fun i => i ∈ R.strand e) := by ext; simp
  rw [eq,sum_filter]
  apply sum_congr rfl
  · intro i _
    rw [Fintype.sum_bool]
    rcases v with x|y <;>
      cases hi : R.act i <;>
      simp [Pattern.Touch,Pattern.Lend,Pattern.Rend,← R.on_iff,hi,and_comm] <;>
      split_ifs <;> rfl

theorem active_degree (v : P.V) : (active R.act v).card = R.degree v := by
  simp_rw [degree,← R.count]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ active R.act v, (1:ℕ) := by simp
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨e,he⟩ := Option.ne_none_iff_exists'.mp (active_iff.mp hi).2
      simp [he]

theorem hit (i : P.Flag) {e : S.E} (hi : R.act i.1 = some e) :
    0 < P.hits (R.strand e) (P.endpoint i) := by
  refine Pattern.hits_pos.mpr ⟨i.1,(R.on_iff _ _).mp hi,?_⟩
  rcases i with ⟨i,b⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

end Layout
end Net
end TensorFrontier.Hom
