import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Finite count vectors and equality of multisets -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom

variable {I B J : Type} [Fintype I] [Fintype B]

def tally (f : I → B) (b : B) : ℕ := Fintype.card {i // f i = b}

omit [Fintype B] in
theorem tally_filter (f : I → B) (b : B) :
    tally f b = (univ.filter fun i => f i = b).card :=
  Fintype.card_subtype _

omit [Fintype B] in
theorem tally_le (f : I → B) (b : B) : tally f b ≤ Fintype.card I :=
  Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => f i = b))

omit [Fintype B] in
theorem tally_pos (f : I → B) (b : B) : 0 < tally f b ↔ ∃ i, f i = b := by
  simp only [tally_filter,card_pos,filter_nonempty_iff,mem_univ,true_and]

omit [Fintype B] in
theorem match_tally [Fintype J] {f : I → B} {g : J → B} (h : tally f = tally g) :
    ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  let k (b : B) : {i // f i = b} ≃ {j // g j = b} :=
    Fintype.equivOfCardEq (congrFun h b)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight k).trans (Equiv.sigmaFiberEquiv g)),fun i => ?_⟩
  exact (k (f i) ⟨i,rfl⟩).property.symm

omit [Fintype B] in
theorem tally_equiv [Fintype J] {f : I → B} {g : J → B} (e : I ≃ J)
    (h : ∀ i, f i = g (e i)) : tally f = tally g := by
  funext b
  apply Fintype.card_congr
  exact e.subtypeEquiv (fun i => by rw [h i])

theorem prod_tally {R : Type} [CommMonoid R] (f : I → B) (x : B → R) :
    ∏ i, x (f i) = ∏ b, x b ^ tally f b := by
  rw [← Fintype.prod_fiberwise f (fun i => x (f i))]
  apply prod_congr rfl
  intro b _
  have he (i : {i // f i = b}) : x (f i.val) = x b := congrArg x i.property
  simp_rw [he]
  rw [prod_const,card_univ]
  rfl

theorem sum_tally {R : Type} [AddCommMonoid R] (f : I → B) (x : B → R) :
    ∑ i, x (f i) = ∑ b, tally f b • x b := by
  rw [← Fintype.sum_fiberwise f (fun i => x (f i))]
  apply sum_congr rfl
  intro b _
  have he (i : {i // f i = b}) : x (f i.val) = x b := congrArg x i.property
  simp_rw [he]
  rw [sum_const,card_univ]
  rfl

theorem tally_total (f : I → B) : ∑ b, tally f b = Fintype.card I := by
  simpa using (sum_tally f (fun _ => (1 : ℕ))).symm

end TensorFrontier.Hom
