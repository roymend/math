import TensorFrontier.GateSupports
import TensorFrontier.GateComparison

/-!
# Separate support bounds for the two sides

The orbit estimate is applied once to each side. When a side is
small we keep all its names. The threshold for a large side depends
only on the exponent for that side.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open TensorFrontier.Hom.Sym
variable {n m b N l : ℕ} {α : Type} {A : Action n α} {U : Finset (Fin n)}

def Single (A : Action n α) := ∀ π x, A.move π x = A.move (fun _ => π false) x

def Holds (A : Action n α) (U : Finset (Fin n)) (x : α) :=
  ∀ p : Equiv.Perm (Fin n), (∀ i ∈ U, p i = i) → A.move (fun _ => p) x = x

def Limit (b N n : ℕ) := if N ≤ n then 2*b+1 else n

def Ready (b N : ℕ) := ∀ n ≥ N, ∀ {β : Type} (B : Action n β) y,
  B.Distinguishable ((2*b+1)+(2*b+1)) y → (B.orbit ∅ y).card ≤ n^b →
    (B.names y).card ≤ 2*b

theorem ready (b : ℕ) : ∃ N, Ready b N := Action.support_bound _ _

theorem all_names (A : Action n α) (x : α) : Holds A univ x := by
  intro p e
  have a : p = 1 := Equiv.ext (fun i => e i (mem_univ _))
  rw [a]
  exact A.one x

theorem Holds.small (single : Single A) {x : α} (h : Holds A U x) (a : U.card ≤ l) :
    A.Small l x := by
  refine ⟨U.image (fun i => (false,i)),card_image_le.trans a,fun π e => ?_⟩
  rw [single]
  exact h _ fun i hi => congrArg Prod.snd (e (false,i) (mem_image_of_mem _ hi))

theorem supported {B : Multiset α} (single : Single A) (bound : Ready b N)
    (orbit : N ≤ n → (A.bag.orbit ∅ B).card ≤ n^b)
    (children : ∀ v ∈ B, ∃ T, T.card ≤ Limit b N n ∧ Holds A T v) :
    ∃ U, U.card ≤ Limit b N n ∧ Holds A.bag U B := by
  by_cases big : N ≤ n
  · rw [Limit,ite_eq_left big] at children ⊢
    have w : ∀ v ∈ B, A.Small (2*b+1) v := by
      intro v hv
      obtain ⟨T,t,u⟩ := children v hv
      exact u.small single t
    have s := bound _ big A.bag B (Action.bag_witness w) (orbit big)
    refine ⟨(A.bag.names B).image Prod.snd,card_image_le.trans (s.trans (Nat.le_succ _)),?_⟩
    intro p h
    exact (A.bag.least_names B).supports _ fun i hi =>
      Prod.ext rfl (h _ (mem_image_of_mem _ hi))
  exact ⟨univ,by simp [Limit,big],all_names _ _⟩

def rows (n m : ℕ) (F : Type) : Action n (Value n m F) where
  move π v := fun X => v (fun i j => X (π false i) j)
  one _ := rfl
  mul _ _ _ := rfl

def cols (n m : ℕ) (F : Type) : Action m (Value n m F) where
  move π v := fun X => v (fun i j => X i (π false j))
  one _ := rfl
  mul _ _ _ := rfl

theorem pos_limit (b N : ℕ) (i : Fin n) : 1 ≤ Limit b N n := by
  unfold Limit
  split
  · omega
  · exact Nat.zero_lt_of_lt i.isLt

end TensorFrontier.Hom.Rectangular
