import TensorFrontier.Counting
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# A sufficient condition for equivalence in counting logic

At each related pair of partial assignments, exhibit permutations of
the two sorts preserving all currently visible edges. Rebinding any
name along these same permutations must give a related pair again.
The proof uses induction on formulas, including exact counting.
-/
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {d n m : ℕ} {X Y : Table n m}

def transport (u : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin m)) :
    Equiv.Perm (Option (Point n m)) :=
  (Equiv.sumCongr u v).optionCongr

def BijectiveGame (X Y : Table n m) (R : Env d n m → Env d n m → Prop) :=
  ∀ e f, R e f → ∃ (u : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin m)),
    (∀ i, f i = transport u v (e i)) ∧
    (∀ i j a b, e i = some (.inl a) → e j = some (.inr b) → X a b = Y (u a) (v b)) ∧
    (∀ i a, R (update e i (some (.inl a))) (update f i (some (.inl (u a))))) ∧
    (∀ i b, R (update e i (some (.inr b))) (update f i (some (.inr (v b)))))

variable {R : Env d n m → Env d n m → Prop}

theorem BijectiveGame.agree (step : BijectiveGame X Y R) (φ : Formula d) :
    ∀ e f, R e f → (φ.eval X e ↔ φ.eval Y f) := by
  induction φ with
  | top => exact fun _ _ _ => Iff.rfl
  | left i =>
    intro e f h
    obtain ⟨u,v,a,_⟩ := step _ _ h
    rw [Formula.eval,Formula.eval,a]
    rcases e i with _|⟨x|y⟩ <;> simp [transport]
  | right i =>
    intro e f h
    obtain ⟨u,v,a,_⟩ := step _ _ h
    rw [Formula.eval,Formula.eval,a]
    rcases e i with _|⟨x|y⟩ <;> simp [transport]
  | same i j =>
    intro e f h
    obtain ⟨u,v,a,_⟩ := step _ _ h
    rw [Formula.eval,Formula.eval,a,a]
    exact (transport u v).injective.eq_iff.symm
  | edge i j t =>
    intro e f h
    obtain ⟨u,v,a,b,_⟩ := step _ _ h
    rw [Formula.eval,Formula.eval,a,a]
    rcases hi : e i with _|⟨x|y⟩ <;> rcases hj : e j with _|⟨x'|y'⟩ <;>
      try exact Iff.rfl
    exact iff_of_eq (congrArg (· = t) (b i j _ _ hi hj))
  | and _ _ hp hq => exact fun _ _ h => and_congr (hp _ _ h) (hq _ _ h)
  | neg _ hp => exact fun _ _ h => not_congr (hp _ _ h)
  | count i r p ih =>
    intro e f h
    obtain ⟨u,v,_,_,l,t⟩ := step _ _ h
    rw [Formula.eval,Formula.eval]
    apply iff_of_eq
    refine congrArg (· = r) (congrArg₂ Nat.add ?_ ?_)
    · refine Fintype.sum_equiv u _ _ fun x => ?_
      simp only [ih _ _ (l i x)]
    · refine Fintype.sum_equiv v _ _ fun y => ?_
      simp only [ih _ _ (t i y)]

theorem BijectiveGame.indist (step : BijectiveGame X Y R) (initial : R (fun _ => none) (fun _ => none)) :
    Indist d X Y := fun φ _ => step.agree φ _ _ initial

end TensorFrontier.Counting
