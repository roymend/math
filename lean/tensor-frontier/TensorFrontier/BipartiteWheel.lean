import TensorFrontier.ContactCycle
import TensorFrontier.PortPieces

/-!
# The graph corresponding to the matching

The vertices outside the contacts carry two labels, the position
on their shore and the shore itself. A matching joins opposite
shores. Its contribution to the cut is the number of disagreements
between the corresponding bits.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

variable {X U C I : Type}

def rim {p : Perm X} {o : X} (h : connected p o) :
    Rim (Row X) (Inner (Row X)) (Shore X) where
  root := .inl (o,false)
  cycle := perimeter (doubleUp p)
  index := label
  single := long_cycle _ _ (paired h)

theorem interval [Fintype X] {p : Perm X} {o : X} (h : connected p o) :
    (rim h).spaced := by
  intro a
  let σ := doubleUp p
  have q := sum_le_sum (s := univ) (fun c _ => segment σ a c)
  simp only [sum_add_distrib,← mul_sum] at q
  rw [Equiv.sum_comp σ (fun c => (a (.inl c)).toNat)] at q
  rw [ones,ones,ones,Fintype.sum_prod_type (α₁ := Row X) (α₂ := Dozen),
    Fintype.sum_sum_type,Fintype.sum_prod_type (α₁ := Row X) (α₂ := Dozen)]
  change _ ≤ _ + 6 * ((∑ c, changeAt σ a (.inl c)) +
    ∑ c, ∑ i, changeAt σ a (.inr (c,i)))
  linarith only [q]

def pair (π : Perm U) : U × Bool → U × Bool
  | (u,false) => (π u,true)
  | (u,true) => (π.symm u,false)

theorem pair_inv (π : Perm U) : Function.Involutive (pair π) := by
  rintro ⟨u,_|_⟩ <;> simp [pair]

def other (e : U × Bool ≃ I) (π : Perm U) (i : I) := e (pair π (e.symm i))

theorem other_label (π : Perm (Shore X)) (i : Inner (Row X)) :
    side (.inr (other label π i)) = !side (.inr i) := by
  obtain ⟨⟨x,b⟩,rfl⟩ := label.surjective i
  rw [other,symm_apply_apply,sign_label,sign_label]
  cases b <;> rfl

def piece (p : Perm X) (π : Perm (Shore X)) : Piece (Row X) (Inner (Row X)) where
  rim := perimeter (doubleUp p)
  extra := other label π
  loopless := by
    intro v hv
    have h := opposite p v
    rw [hv] at h
    cases e : side v <;> simp [e] at h
  invol := by
    intro i
    simp only [other,symm_apply_apply,pair_inv π (label.symm i),apply_symm_apply]
  different := by
    intro i hi
    have h := other_label π i
    rw [hi] at h
    cases e : side (.inr i) <;> simp [e] at h

theorem as_real (b c : Bool) : ((xor b c).toNat : ℝ) = bit b c := by
  cases b <;> cases c <;> norm_num [bit]

theorem border_value [Fintype C] [Fintype I] (R : Rim C I U)
    (a : C ⊕ I → Bool) :
    (ones (R.border a) : ℝ) = ∑ i, bit (a i) (a (R.cycle i)) := by
  simp only [ones,Rim.border,Nat.cast_sum,as_real]

theorem mismatch_value [Fintype U] [Fintype I] (R : Rim C I U)
    (π : Perm U) (a : C ⊕ I → Bool) :
    (ones (R.miss π a) : ℝ) =
      (∑ i : I, bit (a (.inr i)) (a (.inr (other R.index π i)))) / 2 := by
  have reverse : (∑ i, bit (R.line a true i) (R.line a false (π.symm i))) =
      ∑ i, bit (R.line a false i) (R.line a true (π i)) := by
    rw [← Equiv.sum_comp π (fun i => bit (R.line a true i) (R.line a false (π.symm i)))]
    apply sum_congr rfl
    intro i _
    rw [symm_apply_apply,swap_bit]
  rw [← Equiv.sum_comp R.index (fun i => bit (a (.inr i)) (a (.inr (other R.index π i)))),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,other,symm_apply_apply,pair,sum_add_distrib,ones,
    Rim.miss,Nat.cast_sum,as_real]
  unfold Rim.line at *
  rw [reverse,← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end TensorFrontier.Cubic.Parity.Amp
