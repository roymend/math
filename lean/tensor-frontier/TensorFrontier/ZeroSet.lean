import TensorFrontier.PowerMap
import TensorFrontier.Extension

/-!
# Prescribe the exact zero pattern of power sums

For a forbidden set A of size a take a+1 algebraically independent
numbers. Adjoin a numbers whose A-moments are the opposite of the
original ones. No further positive moment can cancel, as that would
give a+1 independent values in a polynomial ring on a variables.
-/
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed L]

def Rich (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ I : Type, ∀ [Fintype I], ∃ x : I → L, AlgebraicIndependent K x

/-- Length 2a+1 suffices to annihilate exactly the specified a orders. -/
theorem zero_pattern (rich : Rich K L) {I : Type} [Fintype I] (a : I → ℕ)
    (hp : ∀ i, 0 < a i) (hi : Function.Injective a) :
    ∃ w : Option I ⊕ I → L, ∀ b : ℕ, 0 < b → (moment w b = 0 ↔ b ∈ Set.range a) := by
  obtain ⟨x,hx⟩ := rich (Option I)
  have expanded (b : ℕ) (hb : 0 < b) (ha : b ∉ Set.range a) :
      AlgebraicIndependent K (fun j : Option I => moment x (j.elim b a)) := by
    apply independent_values hx (fun j : Option I => j.elim b a)
    · intro j
      cases j
      · exact hb
      · exact hp _
    · rintro (_|i) (_|j) eq
      · rfl
      · exact (ha ⟨j,eq.symm⟩).elim
      · exact (ha ⟨i,eq⟩).elim
      · exact congrArg some (hi eq)
  have hxA : AlgebraicIndependent K (fun i => moment x (a i)) := by
    let b := (∑ i, a i) + 1
    have hb : b ∉ Set.range a := by
      rintro ⟨i,hi'⟩
      exact (Nat.lt_succ_self _).not_ge (hi' ▸ single_le_sum (f := a)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
    exact (expanded b (Nat.succ_pos _) hb).comp some (Option.some_injective I)
  obtain ⟨g,hg⟩ := extend (independent_powers K a hp hi) (negate hxA)
  let y (i : I) := g (X i)
  have ev (b : ℕ) : g (moment (fun i : I => X i) b) = moment y b := by
    simp only [moment,map_sum,map_pow,y]
  refine ⟨Sum.elim x y, fun b hb => ?_⟩
  have eq : moment (Sum.elim x y) b = moment x b + moment y b := by
    simp only [moment,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [eq,← ev,add_eq_zero_iff_neg_eq]
  constructor
  · intro h
    by_contra ha
    apply overcrowded (negate (expanded b hb ha)) g
      (fun j : Option I => moment (fun i : I => X i) (j.elim b a))
    rintro (_ | i)
    · exact h.symm
    · exact hg i
  · rintro ⟨i,rfl⟩
    exact (hg i).symm

end TensorFrontier.Moments
