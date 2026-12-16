import TensorFrontier.WireTest

/-!
# Preventing cancellation on compressed transversals

On each requested diagonal the polynomial in the tags has a
distinguished nonzero coefficient. Their product is nonzero, so an
infinite field provides one specialization for all diagonals at once.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]

namespace WireTest
variable {E : Type} {v : E × Bool → Fin k} {o : E × Bool → Slot k r}
  {read : E × Bool → Fin q → Fin t} {w : Word k q → K}


theorem alive (hr : 2 ≤ r) (hk : r ≤ k) (dec : Decodes (support w) v read)
    {y : E × Bool → Fin t} (diag : Diagonal y) :
    polynomial r (fiber v read w y) ≠ 0 := by
  obtain ⟨x,hx,hit⟩ := dec y
  have ok : Match v read x y := ⟨diag,hit⟩
  intro zero
  have h := read_coeff hr hk (fiber v read w y) x
  exact (supported ..).mp hx (by simpa [zero,coeffVector,fiber,ok] using h.symm)

theorem no_other {y : E × Bool → Fin t} (bad : ¬ Diagonal y) :
    polynomial r (fiber v read w y) = 0 := by
  simp [polynomial,fiber,Match,bad]

variable [Infinite K] [Fintype E]

theorem full (hr : 2 ≤ r) (hk : r ≤ k) (good : ∀ i, v i ∈ (o i).val)
    (dec : Decodes (support w) v read) :
    ∃ Y : Tables K (Variable k r q) o t, State.FullOn univ (Y.part univ (polynomial r w)) := by
  let y (z : E → Fin t) : E × Bool → Fin t := fun i => z i.1
  let f (z : E → Fin t) := polynomial r (fiber v read w (y z))
  have all : (∏ z, f z) ≠ 0 :=
    prod_ne_zero_iff.mpr fun z _ => alive hr hk dec (y := y z) (fun _ => rfl)
  have simult : ∃ tags : Variable k r q → K, ∀ z, eval tags (f z) ≠ 0 := by
    by_contra! no
    apply all
    apply MvPolynomial.funext
    intro tags
    obtain ⟨z,zero⟩ := no tags
    rw [map_zero,map_prod]
    exact prod_eq_zero (mem_univ z) zero
  obtain ⟨tags,live⟩ := simult
  refine ⟨specialize v o read tags,fun p h => ?_,fun z => ⟨y z,?_,fun _ _ => rfl⟩⟩
  · have diag : Diagonal p := by
      by_contra bad
      apply h
      rw [evaluate hr hk good,no_other bad,map_zero]
    exact fun e _ => diag e
  · rw [evaluate hr hk good]
    exact live z

end WireTest

end TensorFrontier.Robust
