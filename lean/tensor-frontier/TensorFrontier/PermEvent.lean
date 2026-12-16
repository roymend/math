import TensorFrontier.RimMatching
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm

/-!
# A counting bound for one event in a random perfect matching

On two shores of equal size a matching is a permutation. For two
specified subsets the fraction of matchings that take one onto
the other is at most the reciprocal of a binomial coefficient.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

variable {U : Type} [Fintype U]

theorem move {s t : Finset U} (e : s.card = t.card) :
    ∃ σ : Perm U, ∀ u, σ u ∈ t ↔ u ∈ s := by
  have hc : Fintype.card {u // u ∈ s} = Fintype.card {u // u ∈ t} := by
    simpa using e
  let a := Fintype.equivOfCardEq hc
  have ho : Fintype.card {u // u ∉ s} = Fintype.card {u // u ∉ t} := by
    rw [Fintype.card_subtype_compl (· ∈ s),Fintype.card_subtype_compl (· ∈ t),hc]
  let b := Fintype.equivOfCardEq ho
  refine ⟨((sumCompl (· ∈ s)).symm.trans (sumCongr a b)).trans (sumCompl (· ∈ t)),?_⟩
  intro u
  by_cases h : u ∈ s
  · rw [trans_apply,trans_apply,sumCompl_symm_apply_of_pos h]
    exact iff_of_true (a ⟨u,h⟩).property h
  · rw [trans_apply,trans_apply,sumCompl_symm_apply_of_neg h]
    exact iff_of_false (b ⟨u,h⟩).property h

def event (s t : Finset U) : Finset (Perm U) :=
  univ.filter (fun π => ∀ u, π u ∈ t ↔ u ∈ s)

theorem event_bound (s t : Finset U) :
    (event s t).card * (Fintype.card U).choose t.card ≤ Fintype.card (Perm U) := by
  let A := powersetCard t.card (univ : Finset U)
  have eq (a : ↥A) : t.card = a.val.card := ((mem_powersetCard.mp a.property).2).symm
  choose σ hσ using fun a => move (eq a)
  let g : (↥(event s t) × ↥A) → Perm U := fun v => v.1.val.trans (σ v.2)
  have use (v : (↥(event s t) × ↥A)) (x : U) :
      g v x ∈ v.2.val ↔ x ∈ s :=
    (hσ _ _).trans ((mem_filter.mp v.1.property).2 x)
  have inj : Function.Injective g := by
    rintro ⟨p,a⟩ ⟨q,b⟩ e
    have same : a = b := by
      apply Subtype.ext
      ext y
      obtain ⟨x,rfl⟩ := (g (p,a)).surjective y
      have k := use (q,b) x
      rw [← e] at k
      exact (use (p,a) x).trans k.symm
    subst b
    have sameP : p = q := Subtype.ext (Equiv.ext fun x =>
      (σ a).injective (congrArg (fun f : Perm U => f x) e))
    rw [sameP]
  simpa [A] using Fintype.card_le_of_injective g inj

end TensorFrontier.Cubic.Parity.Amp
