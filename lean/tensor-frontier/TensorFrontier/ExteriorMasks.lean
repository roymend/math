import TensorFrontier.MarkedSlots
import Mathlib.Data.Fintype.Perm

/-!
# Four counts select the desired permutations

Two masks force all frozen entries by requiring the maximum or
minimum possible number of ones. Two more masks count exceptional
rows and columns via one probe on the opposite side.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

variable {X Y : Type} [Fintype X] [Fintype Y] {M : X → Y → Bool} {k q : ℕ}
  (A : Side M k q) (B : Side (Function.swap M) k q) (N : X → Y → Bool)

abbrev Mask (X Y : Type) := Finset (X × Y)

def tests (b : Bool) : Mask X Y :=
  univ.filter fun z => frozen A B z.1 z.2 ∧ M z.1 z.2 = b

def rowProbe : Mask X Y := A.active.image fun x => (x,probe A B)
def colProbe : Mask X Y := B.active.image fun y => (probe B A,y)

def masks : List (Mask X Y) := [tests A B true, tests A B false,rowProbe A B,colProbe A B]

def score (D : Mask X Y) (N : X → Y → Bool) := (D.filter fun z => N z.1 z.2 = true).card

def Chosen (M : X → Y → Bool) (L : List (Mask X Y)) (N : X → Y → Bool) :=
  ∀ D ∈ L, score D N = score D M

omit [Fintype X] in
private theorem counted (s : Finset X) (w : X → Bool) :
    (s.filter fun x => w x = true).card = ∑ x ∈ s, (w x).toNat := by
  calc
    _ = ∑ _ ∈ s.filter (fun x => w x = true), (1:ℕ) := by simp
    _ = _ := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by cases w i <;> simp

theorem row_measure : score (rowProbe A B) N = probeCount A B N := by
  unfold rowProbe score probeCount
  rw [filter_image,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  exact counted _ _

theorem col_measure :
    score (colProbe A B) N = probeCount B A (Function.swap N) := by
  unfold colProbe score probeCount
  rw [filter_image,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  exact counted _ _

theorem frozen_scores :
    score (tests A B true) M = (tests A B true).card ∧ score (tests A B false) M = 0 := by
  constructor
  · rw [score,filter_true_of_mem (fun _ h => (mem_filter.mp h).2.2)]
  · rw [score,card_eq_zero,filter_eq_empty_iff]
    intro z hz
    simp [(mem_filter.mp hz).2.2]

theorem pins_iff :
    (score (tests A B true) N = score (tests A B true) M ∧
    score (tests A B false) N = score (tests A B false) M) ↔ Pins A B N := by
  constructor
  · rintro ⟨u,v⟩
    rw [(frozen_scores A B).1] at u
    rw [(frozen_scores A B).2,score,card_eq_zero,filter_eq_empty_iff] at v
    intro x y e
    cases t : M x y
    · have hy : (x,y) ∈ tests A B false := mem_filter.mpr ⟨mem_univ _,e,t⟩
      exact Bool.eq_false_iff.mpr (v hy)
    · have g := eq_of_subset_of_card_le (filter_subset _ (tests A B true)) u.ge
      have a : (x,y) ∈ tests A B true := mem_filter.mpr ⟨mem_univ _,e,t⟩
      rw [← g] at a
      exact (mem_filter.mp a).2
  intro pin
  have both (b : Bool) : score (tests A B b) N = score (tests A B b) M := by
    unfold score
    congr 1
    apply filter_congr
    intro z h
    rw [pin _ _ (mem_filter.mp h).2.1]
  exact ⟨both _,both _⟩

theorem chosen_iff :
    Chosen M (masks A B) N ↔ Pins A B N ∧
      probeCount A B N = probeCount A B M ∧
      probeCount B A (Function.swap N) = probeCount B A (Function.swap M) := by
  simp only [Chosen,masks,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    forall_const, and_true,row_measure,col_measure,← pins_iff,and_assoc]

end TensorFrontier.Hom.Inj.Saturated
