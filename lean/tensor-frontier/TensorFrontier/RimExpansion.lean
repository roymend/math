import TensorFrontier.RimSpread

/-!
# Existence of a matching with the contact expansion property

The matching comes from the full finite set of permutations. The
proof is an existence argument for a constant graph. It does not
sample a matching on any input to the reduction.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

namespace Rim
variable {C I U : Type} [Fintype C] [Fintype I] [Fintype U]
variable {d : ℕ} (R : Rim C I U)

def flaws (z : Code ((C ⊕ I) ⊕ U)) :=
  univ.filter (fun π : Perm U => ∃ a, R.Fails π a ∧ R.record π a = z)

theorem same_event (π : Perm U) (a : C ⊕ I → Bool) :
    R.flaws (R.record π a) ⊆ event (support (R.line a true ∘ π)) (support (R.line a true)) := by
  intro σ h
  obtain ⟨b,_,e⟩ := (mem_filter.mp h).2
  obtain ⟨rfl,k⟩ := R.recover π a e.symm
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro u
  have bits : R.line a true (π u) = R.line a true (σ u) := by
    have l := congrFun k u
    unfold miss at l
    revert l
    cases R.line a false u <;> cases R.line a true (π u) <;> cases R.line a true (σ u) <;> decide
  simp [support,bits]

theorem uncommon (hu : Fintype.card U = 12*d) (hs : R.spaced) :
    Rare d R.flaws := by
  intro z _
  by_cases e : (R.flaws z).Nonempty
  · obtain ⟨π,k⟩ := e
    obtain ⟨a,fa,rfl⟩ := (mem_filter.mp k).2
    obtain ⟨l,r⟩ := R.double π a hs fa
    refine le_trans ?_ (event_bound (support (R.line a true ∘ π)) (support (R.line a true)))
    refine Nat.mul_le_mul (card_le_card (R.same_event π a)) ?_
    rw [length,card_support,← hu]
    exact near_edge l r
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty,zero_mul]
    exact Nat.zero_le _

theorem matching (hd : 100 ≤ d) (hc : Fintype.card C = 2*d)
    (hu : Fintype.card U = 12*d) (hs : R.spaced) :
    ∃ π : Perm U, ∀ a, ones (fun c => a (.inl c)) ≤ R.fee π a ∨
      ones (fun c => !a (.inl c)) ≤ R.fee π a := by
  have hr : Fintype.card ((C ⊕ I) ⊕ U) = 38*d := by
    rw [Fintype.card_sum,Fintype.card_sum,← Fintype.card_congr R.index,
      Fintype.card_prod,Fintype.card_bool,hc,hu]
    omega
  obtain ⟨π,hπ⟩ := avoid hd hr _ (R.uncommon hu hs)
  refine ⟨π,?_⟩
  intro a
  by_contra! h
  have short := R.short π a hc h
  apply hπ (R.record π a) (by rw [R.length]; exact short)
  exact mem_filter.mpr ⟨mem_univ _,a,h,rfl⟩

end Rim

end TensorFrontier.Cubic.Parity.Amp
