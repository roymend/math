import TensorFrontier.Counting
import TensorFrontier.Tallies

/-!
# Finite tests of logical profiles

For any finite list of structures with partial assignments, agreement
with a proposed profile can be tested by one finite formula. This
also covers a proposed profile realized by no member of the list.
-/
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace TensorFrontier.Counting.Play
variable {d n m : ℕ}

abbrev State (d n m : ℕ) := Table n m × Env d n m
abbrev Profile (S : Finset (Fin d)) := {p : Formula d // p.free ⊆ S} → Prop

def profile (S : Finset (Fin d)) (a : State d n m) : Profile S :=
  fun p => p.val.eval a.1 a.2

def Same (S : Finset (Fin d)) (X Y : Table n m) (e f : Env d n m) :=
  profile S (X,e) = profile S (Y,f)

variable {S : Finset (Fin d)} {X Y : Table n m} {e f : Env d n m}

theorem Same.test (h : Same S X Y e f) (p : Formula d) (ok : p.free ⊆ S) :
    p.eval X e ↔ p.eval Y f :=
  iff_of_eq (congrFun h ⟨p,ok⟩)

theorem initial (h : Indist d X Y) : Same (d := d) ∅ X Y (fun _ => none) (fun _ => none) := by
  unfold Same
  apply funext
  intro p
  exact propext (h p.val (Subset.antisymm p.property (empty_subset _)))

theorem finite_test (b : Profile S) (B : Finset (State d n m)) :
    ∃ p : Formula d, p.free ⊆ S ∧
      (∀ a : State d n m, profile S a = b → p.eval a.1 a.2) ∧
      (∀ a ∈ B, p.eval a.1 a.2 → profile S a = b) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨.top,empty_subset _,fun _ _ => True.intro,by simp⟩
  | @insert a B _ ih =>
    obtain ⟨p,hp,r,t⟩ := ih
    by_cases ha : profile S a = b
    · refine ⟨p,hp,r,fun z hz e => ?_⟩
      rcases mem_insert.mp hz with rfl|u
      · exact ha
      · exact t _ u e
    obtain ⟨q,hq⟩ := ne_iff.mp ha
    have sep : ∃ w : Formula d, w.free ⊆ S ∧ ¬ w.eval a.1 a.2 ∧
        ∀ z : State d n m, profile S z = b → w.eval z.1 z.2 := by
      by_cases h : b q
      · refine ⟨q.val,q.property,fun e => hq (propext ⟨fun _ => h,fun _ => e⟩),?_⟩
        exact fun z u => (iff_of_eq (congrFun u q)).mpr h
      · refine ⟨.neg q.val,q.property,fun e => hq (propext
          ⟨fun u => (e u).elim,fun u => (h u).elim⟩),?_⟩
        exact fun z u v => h ((iff_of_eq (congrFun u q)).mp v)
    obtain ⟨w,hw,bad,good⟩ := sep
    refine ⟨.and p w,union_subset hp hw,fun z u => ⟨r z u,good z u⟩,fun z hz e => ?_⟩
    rcases mem_insert.mp hz with rfl|u
    · exact (bad e.2).elim
    · exact t _ u e.1

end TensorFrontier.Counting.Play
