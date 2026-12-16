import TensorFrontier.Counting

/-! # Transposing a matrix preserves counting equivalence -/
noncomputable section
open Finset Function
open scoped Classical
namespace TensorFrontier.Counting

variable {k n m : ℕ}

def Formula.dual : Formula k → Formula k
  | .top => .top
  | .left i => .right i
  | .right i => .left i
  | .same i j => .same i j
  | .edge i j q => .edge j i q
  | .and a b => .and a.dual b.dual
  | .neg a => .neg a.dual
  | .count i r a => .count i r a.dual

theorem Formula.free_dual (p : Formula k) : p.dual.free = p.free := by
  induction p <;> simp_all [dual,free,pair_comm]

def opposite : Option (Point n m) ≃ Option (Point m n) :=
  Equiv.optionCongr (Equiv.sumComm _ _)

theorem left_opposite (u : Option (Point n m)) (i : Fin n) :
    opposite u = some (.inr i) ↔ u = some (.inl i) :=
  (opposite.injective.eq_iff (a := u) (b := some (.inl i)))

theorem right_opposite (u : Option (Point n m)) (i : Fin m) :
    opposite u = some (.inl i) ↔ u = some (.inr i) :=
  (opposite.injective.eq_iff (a := u) (b := some (.inr i)))

theorem Formula.eval_dual (p : Formula k) (X : Table n m) (e : Env k n m) :
    p.dual.eval X e ↔ p.eval (flip X) (opposite ∘ e) := by
  induction p generalizing e with
  | top => rfl
  | left i => simp [dual,eval,right_opposite]
  | right i => simp [dual,eval,left_opposite]
  | same i j => simp [dual,eval]
  | edge i j q =>
    simp only [dual,eval,comp_apply]
    rcases e i with _|⟨a|b⟩ <;> rcases e j with _|⟨u|v⟩ <;> rfl
  | and a b l r => simp only [dual,eval,l,r]
  | neg a h => simp only [dual,eval,h]
  | count i r a h =>
    have eq (z) : opposite ∘ update e i z = update (opposite ∘ e) i (opposite z) := by
      funext j
      by_cases t : j = i
      · subst j;simp
      simp [update_of_ne t]
    simp only [dual,eval,h,eq]
    rw [add_comm]
    rfl

theorem Indist.flip {X Y : Table n m} (h : Indist k X Y) :
    Indist k (_root_.flip X) (_root_.flip Y) := by
  intro p a
  have t := h p.dual ((Formula.free_dual _).trans a)
  rw [Formula.eval_dual,Formula.eval_dual] at t
  exact t

end TensorFrontier.Counting
