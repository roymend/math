import TensorFrontier.RimMarks

/-!
# A failed cut forces a large image and a large complement

The spacing inequality charges the missing selected checkers to
transitions along the rim. The two shores differ in their counts
of selected checkers by at most the number of mismatched pairs.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

namespace Rim
variable {C I U : Type} [Fintype C] [Fintype I] [Fintype U]
variable {d : ℕ} (R : Rim C I U)

def spaced := ∀ a : C ⊕ I → Bool, 12 * ones (fun c => a (.inl c)) ≤
  ones (fun i => a (.inr i)) + 6 * ones (R.border a)

def Fails (π : Perm U) (a : C ⊕ I → Bool) :=
  R.fee π a < ones (fun c => a (.inl c)) ∧
  R.fee π a < ones (fun c => !a (.inl c))

variable (π : Perm U) (a : C ⊕ I → Bool)

omit [Fintype C] in
theorem compare :
    ones (fun i => a (.inr i)) ≤ 2 * ones (R.line a true) + ones (R.miss π a) := by
  have h : ones (R.line a false) ≤ ones (R.line a true) + ones (R.miss π a) := by
    unfold ones
    rw [← Equiv.sum_comp π (fun u => (R.line a true u).toNat), ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold miss
    cases R.line a false i <;> cases R.line a true (π i) <;> decide
  have e : ones (fun i => a (.inr i)) = ones (R.line a true) + ones (R.line a false) := by
    unfold ones
    rw [← Equiv.sum_comp R.index (fun i => (a (.inr i)).toNat),
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,line,sum_add_distrib]
  omega

theorem invert :
    R.fee π (fun x => !a x) = R.fee π a := by
  have nb : R.border (fun x => !a x) = R.border a := by
    funext x
    dsimp only [border]
    cases a x <;> cases a (R.cycle x) <;> rfl
  have nm : R.miss π (fun x => !a x) = R.miss π a := by
    funext x
    dsimp only [miss,line]
    generalize a (.inr (R.index (x,false))) = s
    generalize a (.inr (R.index (π x,true))) = t
    cases s <;> cases t <;> rfl
  rw [fee,nb,nm,fee]

theorem shore (hs : R.spaced) (h : R.fee π a < ones (fun c => a (.inl c))) :
    3 * (R.fee π a + 2) ≤ ones (R.line a true) := by
  have gap := hs a
  have comp := R.compare π a
  unfold fee at *
  omega

theorem double (hs : R.spaced) (h : R.Fails π a) :
    3 * (R.fee π a + 2) ≤ ones (R.line a true) ∧
    3 * (R.fee π a + 2) + ones (R.line a true) ≤ Fintype.card U := by
  have lo := R.shore π a hs h.1
  have hi := R.shore π (fun x => !a x) hs (by rw [invert]; exact h.2)
  rw [invert] at hi
  refine ⟨lo,?_⟩
  have en := two_sides (R.line a true)
  rw [← en,add_comm (ones _)]
  exact Nat.add_le_add_right hi _

theorem short (hc : Fintype.card C = 2*d) (h : R.Fails π a) : R.fee π a < d := by
  have all := two_sides (fun c => a (.inl c))
  rw [hc] at all
  unfold Fails at h
  omega

end Rim

end TensorFrontier.Cubic.Parity.Amp
