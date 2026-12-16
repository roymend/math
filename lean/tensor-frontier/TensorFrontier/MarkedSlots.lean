import TensorFrontier.PinExterior
import Mathlib.Data.Fintype.BigOperators

/-! # Counting the exceptional positions with one exterior probe -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

variable {X Y : Type} [Fintype X] [Fintype Y] {M : X → Y → Bool} {k q : ℕ}
  (A : Side M k q) (B : Side (Function.swap M) k q) (N : X → Y → Bool)

def exceptional := univ.filter fun z : Fin k × Fin q => marked A B N (A.pos z.1 z.2)

def probeCount := ∑ x ∈ A.active, (N x (probe A B)).toNat

theorem count_slots :
    (exceptional A B N).card =
    if M A.pair.alt (probe A B) then probeCount A B N else A.active.card - probeCount A B N := by
  let f (z : Fin k × Fin q) := A.pos z.1 z.2
  have inj : Function.Injective f := by
    intro x y e
    exact Prod.ext (A.pos_eq.mp e).1 (A.pos_eq.mp e).2
  let w (z : Fin k × Fin q) := N (f z) (probe A B)
  have cnt : exceptional A B N = univ.filter fun z => w z = M A.pair.alt (probe A B) := by
    ext z
    simp only [exceptional,mem_filter,mem_univ,true_and]
    exact Iff.rfl
  rw [cnt]
  have e : probeCount A B N = ∑ z, (w z).toNat := by
    unfold probeCount Side.active
    rw [sum_image inj.injOn]
  have a : A.active.card = (univ : Finset (Fin k × Fin q)).card :=
    card_image_of_injective _ inj
  have live : ∑ z, (w z).toNat = (univ.filter fun z => w z = true).card := by
    calc
      _ = ∑ z, if w z = true then (1:ℕ) else 0 := ?_
      _ = _ := by rw [← sum_filter];simp
    apply sum_congr rfl
    intro z _
    cases w z <;> simp
  rw [e,a,live]
  cases M A.pair.alt (probe A B)
  · have s := card_filter_add_card_filter_not (s := univ) (p := fun z => w z = true)
    simp only [Bool.not_eq_true] at s
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  · simp

def One (a : Fin k → Fin q) :=
  ∀ i u, marked A B N (A.pos i u) ↔ u = a i

theorem seed_one : One A B M (fun _ => A.seed) := by
  intro i u
  unfold marked
  rw [A.pos_type]
  by_cases e : u = A.seed
  · simp [e]
  simp [e,different A B]

theorem one_card {a : Fin k → Fin q} (w : One A B N a) : (exceptional A B N).card = k := by
  have e : exceptional A B N = univ.image (fun i => (i,a i)) := by
    ext ⟨i,u⟩
    simp [exceptional,eq_comm]
    exact w i u
  rw [e,card_image_of_injective _ (fun i j e => congrArg Prod.fst e)]
  simp

theorem correct_count (h : probeCount A B N = probeCount A B M) :
    (exceptional A B N).card = k := by
  rw [count_slots,h,← count_slots]
  exact one_card A B M (seed_one A B)

theorem spread (h : (exceptional A B N).card = k)
    (all : ∀ i, ∃ u, marked A B N (A.pos i u)) : ∃ a, One A B N a := by
  choose a ha using all
  let g (i : Fin k) := (i,a i)
  have incl : univ.image g ⊆ exceptional A B N := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,ha i⟩
  have e : univ.image g = exceptional A B N := by
    apply eq_of_subset_of_card_le incl
    rw [h,card_image_of_injective _ (fun _ _ t => congrArg Prod.fst t)]
    simp
  refine ⟨a,fun i u => ⟨fun t => ?_,fun h => h.symm ▸ ha i⟩⟩
  have mem : (i,u) ∈ exceptional A B N := mem_filter.mpr ⟨mem_univ _,t⟩
  rw [← e] at mem
  obtain ⟨j,_,v⟩ := mem_image.mp mem
  have : j = i := congrArg Prod.fst v
  subst j
  exact (congrArg Prod.snd v).symm

end TensorFrontier.Hom.Inj.Saturated
