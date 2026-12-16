import TensorFrontier.Frontier

/-! # Sweeps of bounded order and their projections -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Sweep
variable {P : Pattern} {w k : ℕ} {x y z : P.V}

open Border
variable {a b c d : Border P}

/-- The parameter is the width, so the front may contain one extra vertex. -/
inductive Good (w : ℕ) : Border P → Prop
  | start : Good w (first P)
  | see {a b : Border P} : Good w a → a ≤ b → a.past = b.past → b.size ≤ w+1 → Good w b
  | forget {a b : Border P} {x : P.V} : Good w a → b.seen = a.seen → b.past = insert x a.past →
      Good w b

namespace Good

theorem bound (g : Good w a) : a.size ≤ w+1 := by
  induction g with
  | start => exact Nat.zero_le _
  | see _ _ _ s => exact s
  | @forget a b x _ e f ih =>
    have le : b.front ⊆ a.front := by
      unfold front
      rw [e,f]
      exact sdiff_subset_sdiff Subset.rfl (subset_insert ..)
    exact (card_le_card le).trans ih

theorem plan (g : Good w a) : P.Plan .abp w a.past := by
  induction g with
  | start => exact .empty _
  | see _ _ h _ ih => exact h ▸ ih
  | @forget a b x g e f ih =>
    by_cases hx : x ∈ a.past
    · rwa [f,insert_eq_of_mem hx]
    have ca := a.count
    have cb := b.count
    rw [f,e,card_insert_of_notMem hx] at cb
    have bd : (boundary b.past).card ≤ w :=
      (card_le_card b.boundary_sub).trans (by change b.size ≤ w; have := g.bound;omega)
    rw [f] at bd ⊢
    exact .remove hx (by simp) (fun _ => bd) ih

theorem width (g : Good w a) (e : a.seen = univ) : P.Width .abp w := by
  have all (s : Finset P.V) : Good w ⟨s ∪ a.past,univ,subset_univ _,by simp⟩ := by
    induction s using Finset.induction_on with
    | empty =>
      convert g using 1
      exact Border.ext (empty_union _) e.symm
    | @insert x t _ ih =>
      exact ih.forget (x := x) rfl (insert_union ..)
  have h : P.Plan .abp w (univ ∪ a.past) := (all univ).plan
  rw [union_eq_left.mpr (subset_univ _)] at h
  exact h.width

theorem project_aux (g : Good w a) (m : ∀ d ≤ a, c.size ≤ (d ⊔ c).size) :
    Good w (a ⊓ c) := by
  induction g with
  | start =>
    rw [inf_eq_left.mpr (first_le c)]
    exact .start
  | @see a b _ le e s ih =>
    refine .see (ih (fun d l => m d (l.trans le))) (inf_le_inf le le_rfl) ?_ ?_
    · exact congrArg (· ∩ c.past) e
    · have := modular b c
      have := m b le_rfl
      omega
  | @forget a b x _ e f ih =>
    have le : a ≤ b := ⟨by rw [f];exact subset_insert ..,e.symm.subset⟩
    have g := ih (fun d l => m d (l.trans le))
    have eq : (b ⊓ c).seen = (a ⊓ c).seen := congrArg (· ∩ c.seen) e
    by_cases hx : x ∈ c.past
    · refine .forget (x := x) g eq ?_
      change b.past ∩ c.past = insert x (a.past ∩ c.past)
      rw [f,insert_inter_of_mem hx]
    · have he : b ⊓ c = a ⊓ c := by
        refine Border.ext ?_ eq
        change b.past ∩ c.past = a.past ∩ c.past
        rw [f,insert_inter_of_notMem hx]
      exact he.symm ▸ g

theorem project (g : Good w b) (l : a ≤ b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ Good w c ∧ ∀ d, a ≤ d → d ≤ b → c.size ≤ d.size := by
  let S := univ.filter (fun d => a ≤ d ∧ d ≤ b)
  obtain ⟨c,hc,h⟩ := S.exists_min_image Border.size
    ⟨a,mem_filter.mpr ⟨mem_univ _,le_rfl,l⟩⟩
  obtain ⟨l,r⟩ := (mem_filter.mp hc).2
  have mn (d) (i : a ≤ d) (j : d ≤ b) : c.size ≤ d.size :=
    h _ (mem_filter.mpr ⟨mem_univ _,i,j⟩)
  refine ⟨c,l,r,?_,mn⟩
  rw [← inf_eq_right.mpr r]
  exact project_aux g fun _ hd => mn _ (l.trans le_sup_right) (sup_le hd r)

end Good
end Sweep
end TensorFrontier.Hom
