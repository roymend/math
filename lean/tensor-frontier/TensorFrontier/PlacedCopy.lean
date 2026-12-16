import TensorFrontier.Append

/-!
# From grouped diagonals to prices at a finite set of occupied sites

The anchor can appear twice in the list. Grouping the supplied and
returned diagonals charges the price of the occupied set in both cases.
-/
noncomputable section
open OAI OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.Broadcast

variable {I K : Type} [Fintype I] [Field K] {k q : ℕ}

variable (T : Raw.{0} I K) (σ : Old k → I) (z : I) (u : ∀ r, T.Leg (σ r) → Fin q)
  (agree : ∀ r x, T.coeff x ≠ 0 → u r (x (σ r)) = u none (x (σ none)))

variable {X : Type} [MetricSpace X]

include agree in
theorem price [Infinite K] [Nontrivial I] (P : SpectralPlacementPrices K X) (x : I ↪ X)
    (hq : 0 < q) (hT : T.coeff ≠ 0) :
    P.price (T.appendLabel z (Fin q) (fun y => u none (y (σ none)))) x ≤ P.price T x +
      (P.diagonal ((univ.image (extend σ z)).map x) -
        P.diagonal ((univ.image σ).map x)) * Real.logb 2 q := by
  obtain ⟨φ,hφ⟩ := P.normalized x
  let c := P.price (Raw.diagonal I K (Fin 2)) x
  have hc : 0 ≤ c := (P.diagonal_pos x).le
  have diag {H : Type} [Fintype H] [Nonempty H] (f : H → I) :
      P.diagonal ((univ.image f).map x) =
        rawLogPrice φ c ((Raw.diagonal H K (Fin 2)).group f) := by
    rw [map_eq_image,image_image,← P.price_binaryDiagonal_eq,P.group]
    exact hφ _ (group_nonzero _)
  rw [diag,diag,hφ T hT,hφ _ ((T.appendLabel_nonzero_iff ..).mpr hT)]
  exact increment φ c T σ z u agree hc hq hT

omit [Fintype I] in
theorem occupied : univ.image (extend σ z) = insert z (univ.image σ) := by
  ext i
  simp [Option.exists,extend,eq_comm (a := z) (b := i)]

open TensorFrontier.State

variable (T : (I → Fin q) → K) (a : I) (S : Finset I)


def enumerate : Old S.card → I
  | none => a
  | some j => (S.equivFin.symm j).val

omit [Fintype I] in
theorem range_old (ha : a ∈ S) : univ.image (enumerate a S) = S := by
  ext i
  constructor
  · rintro h
    obtain ⟨_|j,_,rfl⟩ := mem_image.mp h
    · exact ha
    · exact (S.equivFin.symm j).property
  · intro h
    exact mem_image.mpr ⟨some (S.equivFin ⟨i,h⟩),mem_univ _,by simp [enumerate]⟩

theorem price_step [Infinite K] [Nontrivial I] (P : SpectralPlacementPrices K X) (x : I ↪ X)
    (hq : 0 < q) (ht : T ≠ 0) (ha : a ∈ S) (hz : z ∉ S) :
    P.price (marked T a (insert z S)) x ≤ P.price (marked T a S) x +
      (P.diagonal ((insert z S).map x) - P.diagonal (S.map x)) * Real.logb 2 q := by
  let σ := enumerate a S
  let u : ∀ r : Old S.card, (marked T a S).Leg (σ r) → Fin q
    | none => Prod.fst
    | some _ => Prod.snd
  have agree (r y) (hy : (marked T a S).coeff y ≠ 0) :
      u r (y (σ r)) = u none (y (σ none)) := by
    cases r with
    | none => rfl
    | some j => exact visible T a S (S.equivFin.symm j).property _ hy
  have h := price (marked T a S) σ z u agree P x hq (marked_ne T a S ht)
  have ran : univ.image σ = S := range_old a S ha
  rw [occupied,ran] at h
  rw [P.price_eq_of_class_eq x (append_class T a S z hz)]
  exact h

end TensorFrontier.Broadcast
