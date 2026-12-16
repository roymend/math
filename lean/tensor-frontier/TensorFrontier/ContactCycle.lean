import TensorFrontier.TwelveChecks

/-!
# The alternating order of the two copies of each slot

Every finite nonempty type admits a cyclic order. We double this
order, alternate the contact signs, and give each contact its run
of twelve checkers.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

variable {N : ℕ} {X : Type}

theorem cycle_fin (N : ℕ) [NeZero N] : connected (Equiv.addRight (1 : Fin N)) 0 := by
  intro g hg h z
  cases N with
  | zero => exact Fin.elim0 z
  | succ m =>
    induction z using Fin.induction with
    | zero => exact hg
    | succ i ih =>
      have e : i.castSucc + 1 = i.succ := by
        apply Fin.ext
        have hlt := i.isLt
        have pos : 1 < m+1 := by omega
        simp only [Fin.val_add,Fin.val_castSucc,Fin.val_one',Fin.val_succ]
        rw [Nat.mod_eq_of_lt pos,Nat.mod_eq_of_lt (by omega)]
      rw [← e]
      exact (h i.castSucc).trans ih

theorem cyclic (X : Type) [Fintype X] [Nonempty X] : ∃ (p : Perm X) (o : X), connected p o := by
  have : NeZero (Fintype.card X) := ⟨Fintype.card_pos.ne'⟩
  let f := Fintype.equivFin X
  let p := (f.trans (Equiv.addRight 1)).trans f.symm
  refine ⟨p,f.symm 0,?_⟩
  intro g hg h z
  have k : ∀ v, (g ∘ f.symm) (Equiv.addRight 1 v) = (g ∘ f.symm) v := by
    intro v; simpa only [p,trans_apply,apply_symm_apply,Function.comp_apply] using h (f.symm v)
  simpa only [Function.comp_apply,symm_apply_apply] using
    cycle_fin _ (g ∘ f.symm) hg k (f z)

def doubleUp (p : Perm X) : Perm (X × Bool) where
  toFun
    | (x,false) => (x,true)
    | (x,true) => (p x,false)
  invFun
    | (x,true) => (x,false)
    | (x,false) => (p.symm x,true)
  left_inv := by rintro ⟨x,_|_⟩ <;> simp
  right_inv := by rintro ⟨x,_|_⟩ <;> simp

theorem paired {p : Perm X} {o : X} (h : connected p o) :
    connected (doubleUp p) (o,false) := by
  intro g hg step
  have move (x : X) : g (p x,false) = g (x,false) :=
    (step (x,true)).trans (step (x,false))
  have all := h (fun x => g (x,false)) hg move
  rintro ⟨x,_|_⟩
  · exact all x
  · exact (step (x,false)).trans (all x)

abbrev Shore (X : Type) := X × Dozen
abbrev Row (X : Type) := X × Bool

def side : RingPoint (Row X) → Bool
  | .inl (_,b) => !b
  | .inr ((_,b),i) => xor b (decide (i.val % 2 = 1))

def label : (Shore X × Bool) ≃ Inner (Row X) where
  toFun := fun ((x,i),b) => ((x,xor b (decide (i.val % 2 = 1))),i)
  invFun := fun ((x,b),i) => ((x,i),xor b (decide (i.val % 2 = 1)))
  left_inv := by rintro ⟨⟨x,i⟩,b⟩; simp
  right_inv := by rintro ⟨⟨x,b⟩,i⟩; simp

theorem sign_label (t : Shore X × Bool) : side (.inr (label t)) = t.2 := by
  rcases t with ⟨⟨x,i⟩,b⟩
  change xor (xor b (decide (i.val % 2 = 1))) (decide (i.val % 2 = 1)) = b
  simp

theorem opposite (p : Perm X) (v : RingPoint (Row X)) :
    side (perimeter (doubleUp p) v) = !side v := by
  rcases v with ⟨x,_|_⟩|⟨⟨x,_|_⟩,i⟩ <;> first | rfl | fin_cases i <;> rfl

end TensorFrontier.Cubic.Parity.Amp
