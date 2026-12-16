import TensorFrontier.RimExpansion

/-!
# A cycle with twelve checkers after every contact
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

abbrev Dozen := Fin 12
abbrev Inner (C : Type) := C × Dozen
abbrev RingPoint (C : Type) := C ⊕ Inner C

variable {C : Type} (σ : Perm C)

def next : RingPoint C → RingPoint C
  | .inl c => .inr (c,0)
  | .inr (c,i) => if i = 11 then .inl (σ c) else .inr (c,i+1)

def prev : RingPoint C → RingPoint C
  | .inl c => .inr (σ.symm c,11)
  | .inr (c,i) => if i = 0 then .inl c else .inr (c,i-1)

def perimeter : Perm (RingPoint C) where
  toFun := next σ
  invFun := prev σ
  left_inv := by
    rintro (c|⟨c,i⟩)
    · rfl
    fin_cases i <;> first | rfl | simp [next,prev]
  right_inv := by
    rintro (c|⟨c,i⟩)
    · simp [next,prev]
    fin_cases i <;> rfl

def connected {V : Type} (s : Perm V) (o : V) :=
  ∀ g : V → Bool, g o = false → (∀ v, g (s v) = g v) → ∀ v, g v = false

theorem long_cycle (o : C) (h : connected σ o) : connected (perimeter σ) (.inl o) := by
  intro g start step
  have run (c : C) (i : Dozen) : g (.inr (c,i)) = g (.inl c) := by
    induction i using Fin.induction with
    | zero => exact step (.inl c)
    | succ i ih =>
      have k : perimeter σ (.inr (c,i.castSucc)) = .inr (c,i.succ) := by
        fin_cases i <;> rfl
      rw [← k,step,ih]
  have pass (c : C) : g (.inl (σ c)) = g (.inl c) :=
    (step (.inr (c,11))).trans (run c _)
  have all := h (fun c => g (.inl c)) start pass
  rintro (c|⟨c,i⟩)
  · exact all c
  exact (run c i).trans (all c)

private theorem half₁ :
    ∀ a b c d e f g : Bool,
    6 * a.toNat ≤ b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat +
    6 * ((xor a b).toNat + (xor b c).toNat + (xor c d).toNat + (xor d e).toNat +
      (xor e f).toNat + (xor f g).toNat) := by decide +kernel

private theorem half₂ :
    ∀ a b c d e f g : Bool,
    6 * g.toNat ≤ a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat +
    6 * ((xor a b).toNat + (xor b c).toNat + (xor c d).toNat + (xor d e).toNat +
      (xor e f).toNat + (xor f g).toNat) := by decide +kernel

def changeAt (a : RingPoint C → Bool) (v : RingPoint C) :=
  (xor (a v) (a (perimeter σ v))).toNat

theorem segment (a : RingPoint C → Bool) (c : C) :
    6 * (a (.inl c)).toNat + 6 * (a (.inl (σ c))).toNat ≤
      (∑ i : Dozen, (a (.inr (c,i))).toNat) +
        6 * (changeAt σ a (.inl c) + ∑ i : Dozen, changeAt σ a (.inr (c,i))) := by
  let b (i : Dozen) := a (.inr (c,i))
  have l := half₁ (a (.inl c)) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  have r := half₂ (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (a (.inl (σ c)))
  simp only [Dozen,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  unfold changeAt
  linarith! only [l,r, Nat.zero_le (xor (b 5) (b 6)).toNat]

end TensorFrontier.Cubic.Parity.Amp
