import TensorFrontier.Roles

/-! # Colors of unused vertices are irrelevant to the tests -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

namespace Net
variable {S : Net} {P : Pattern} {r : P.V → S.Role} {a : S.Act P}


theorem Flow.change {r' : P.V → S.Role} (h : Flow r a)
    (he : ∀ v ∈ used a, r' v = r v) : Flow r' a := by
  constructor
  · intro i e eq
    rw [he _ (used_of (i := i) (by simp [eq]))]
    exact h.valid i e eq
  · intro p
    rw [← h.once p]
    apply sum_congr rfl
    intro i _
    by_cases hi : a i.1 = none
    · simp [mark,hi]
    · rw [he _ (used_of (i := i) hi)]
  · intro v k
    by_cases hv : v ∈ used a
    · rw [he _ hv]
      exact h.balance v k
    · have hz : active a v = ∅ := not_nonempty_iff_eq_empty.mp (mt used_iff.mpr hv)
      simp [hz]

theorem active_sum {M : Type} [AddCommMonoid M] (a : S.Act P)
    (f : P.Flag → M) (hz : ∀ i, a i.1 = none → f i = 0) :
    ∑ i, f i = ∑ v, ∑ i ∈ active a v, f i := by
  rw [← (univ : Finset P.Flag).sum_fiberwise P.endpoint f]
  apply sum_congr rfl
  intro v _
  symm
  apply sum_subset
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(active_iff.mp hi).1⟩
  · intro i hi hn
    exact hz i (Classical.byContradiction fun he =>
      hn (active_iff.mpr ⟨(mem_filter.mp hi).2,he⟩))

theorem active_prod {M : Type} [CommMonoid M] (a : S.Act P)
    (f : P.Flag → M) (hz : ∀ i, a i.1 = none → f i = 1) :
    ∏ i, f i = ∏ v, ∏ i ∈ active a v, f i := by
  rw [← (univ : Finset P.Flag).prod_fiberwise P.endpoint f]
  apply prod_congr rfl
  intro v _
  symm
  apply prod_subset
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(active_iff.mp hi).1⟩
  · intro i hi hn
    exact hz i (Classical.byContradiction fun he =>
      hn (active_iff.mpr ⟨(mem_filter.mp hi).2,he⟩))

end Net
end TensorFrontier.Hom
