import TensorFrontier.ParityScore

/-!
# The parity test as a graph with eight free contacts

There are four hexagons and four squares. The only other edges
inside the piece join the sixteen pairs of matching endpoints.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

def around : Perm Face :=
  sumCongr (prodCongr (Equiv.refl Four) (Equiv.addRight (1 : Six)))
    (prodCongr (Equiv.refl Four) (Equiv.addRight (1 : Four)))

theorem next_row (i k) :
    around (.inl (i,k)) = .inl (i,k+1) := rfl

theorem next_col (j k) :
    around (.inr (j,k)) = .inr (j,k+1) := rfl

def gate : Piece Inlet Cross where
  rim := (layout.trans around).trans layout.symm
  extra := fun (p,b) => (p,!b)
  loopless := by
    intro v e
    have h : around (layout v) = layout v := (Equiv.symm_apply_eq layout).mp e
    match hv : layout v with
    | .inl (i,k) =>
      rw [hv,next_row,Sum.inl.injEq, Prod.mk.injEq] at h
      exact (show ∀ t : Six, t+1 ≠ t by decide +kernel) k h.2
    | .inr (j,k) =>
      rw [hv,next_col, Sum.inr.injEq, Prod.mk.injEq] at h
      exact (show ∀ t : Four, t+1 ≠ t by decide +kernel) k h.2
  invol := by rintro ⟨p,_|_⟩ <;> rfl
  different := by rintro ⟨p,_|_⟩ <;> simp

def color (v : Rows) (w : Cols) : Face → Bool
  | .inl (i,k) => phase (v i k) (sign k)
  | .inr (j,k) => phase (w j k) (sign k)

def play (v : Rows) (w : Cols) (t : Inlet ⊕ Cross) := color v w (layout t)

theorem play_all (u : Inlet ⊕ Cross → Bool) : ∃ v w, play v w = u := by
  let f (t : Face) := u (layout.symm t)
  let v : Rows := fun i k => phase (f (.inl (i,k))) (sign k)
  let w : Cols := fun j k => phase (f (.inr (j,k))) (sign k)
  have h : color v w = f := by
    funext t
    rcases t with ⟨i,k⟩|⟨j,k⟩ <;> simp [color,v,w,phase_twice]
  exact ⟨v,w,funext fun t => by simp [play,h,f]⟩

def send (a b : Bool) := phase a (!b)

def wire (u : Inlet ⊕ Cross → Bool) (x : Bits) :=
  ∑ q : Inlet, bit (u (.inl q)) (send (x q.1) q.2)

theorem wires (v : Rows) (w : Cols) (x : Bits) :
    wire (play v w) x =
    ∑ i, ((1 - bit (v i 0) (x i)) + (1 - bit (v i 3) (x i))) := by
  unfold wire
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have h (b : Bool) : bit (play v w (.inl (i,b))) (send (x i) b) =
      1 - bit (v i (pin b)) (x i) := by
    change bit (phase _ (sign (pin b))) (phase _ (!b)) = _
    rw [sign_pin,opposite_bit]
  simp only [Fintype.sum_bool, h]; exact add_comm _ _

end TensorFrontier.Cubic.Parity
