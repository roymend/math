import OAI.LinearAlgebra.SpectralBooks.Prices
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.EndpointPrices
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import OAI.LinearAlgebra.SpectralBooks.TensorGroupCompose
import OAI.LinearAlgebra.SpectralBooks.DiagonalMonotonicity

/-! # Tensor prices on one finite list of sites, allowing collisions -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]

namespace Cost

variable (P : SpectralPlacementPrices K X) [Fintype I] [Nonempty I] (x : I → X)

/-- The price of a binary broadcast is the multiplier of a single
normalized spectral point, even on a list with coincident sites. -/
theorem spectrum :
    (∀ T : Raw.{0} I K, P.price T x = 0) ∨
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
      ∀ T : Raw.{0} I K, P.price T x =
        rawLogPrice φ (P.diagonal (Finset.univ.image x)) T := by
  obtain ⟨g,hg,he⟩ := P.exists_spectralPrice_of_placement x
  rcases hg with rfl | ⟨φ,c,_,rfl⟩
  · left
    intro T
    simp [he]
  refine Or.inr ⟨φ, ?_⟩
  rw [← P.price_binaryDiagonal_eq]
  have h : P.price (Raw.diagonal I K (Fin 2)) x = c := by
    rw [he,classPrice_scaled_log,ofRaw_diagonal_fin_eq_natCast]
    change c * Real.logb 2 ((normalizedSpectrum.toRingHom φ (↑(2:ℕ))) : ℝ) = c
    rw [map_natCast]
    simp
  intro T
  rw [h,he,classPrice_scaled_log,rawLogPrice]

theorem mono {T U : Raw.{0} I K} (h : T.Restricts U) :
    P.price T x ≤ P.price U x := by
  rcases spectrum P x with h0 | ⟨φ,he⟩
  · simp [h0]
  rw [he,he]
  exact rawLogPrice_mono φ (P.diagonal_nonneg _) h

theorem nonneg (T : Raw.{0} I K) : 0 ≤ P.price T x := by
  rcases spectrum P x with h0 | ⟨φ,he⟩
  · simp [h0]
  rw [he]
  exact rawLogPrice_nonneg φ (P.diagonal_nonneg _) _

theorem mul_le (T U : Raw.{0} I K) :
    P.price (T.mul U) x ≤ P.price T x + P.price U x := by
  rcases spectrum P x with h0 | ⟨φ,he⟩
  · simp [h0]
  rw [he,he,he]
  exact rawLogPrice_mul_le φ (P.diagonal_nonneg _) T U

theorem mul (T U : Raw.{0} I K) (hT : T.coeff ≠ 0) (hU : U.coeff ≠ 0) :
    P.price (T.mul U) x = P.price T x + P.price U x := by
  rcases spectrum P x with h0 | ⟨φ,he⟩
  · simp [h0]
  rw [he,he,he]
  exact rawLogPrice_mul φ _ T U hT hU

theorem diagonal (A : Type) [Fintype A] [Nonempty A] :
    P.price (Raw.diagonal I K A) x =
      P.diagonal (Finset.univ.image x) * Real.logb 2 (Fintype.card A) := by
  rcases spectrum P x with h0 | ⟨φ,he⟩
  · rw [← P.price_binaryDiagonal_eq,h0,h0,zero_mul]
  rw [← P.price_binaryDiagonal_eq, he, he]
  have h := rawLogPrice_group_diagonal φ (id : I → I) (P.diagonal (Finset.univ.image x)) (α := A)
  unfold rawLogPrice at h
  rw [ofRaw_eq_iff.mpr (Raw.group_id_equivalent _), ofRaw_eq_iff.mpr (Raw.group_id_equivalent _)] at h
  exact h

theorem summand {J : Type} [Fintype J] [Nonempty J] {D : I → Type} [∀ i, Fintype (D i)]
    (T : J → (∀ i, D i) → K) :
    ∃ j, P.price ⟨D,inferInstance,∑ k, T k⟩ x ≤
      P.price ⟨D,inferInstance,T j⟩ x +
        P.diagonal (Finset.univ.image x) * Real.logb 2 (Fintype.card J) := by
  by_cases h : ∑ k, T k = 0
  · refine ⟨Classical.arbitrary J, ?_⟩
    rw [P.zero_tensor _ h]
    exact add_nonneg (nonneg P x _) (mul_nonneg (P.diagonal_nonneg _)
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)))
  rcases spectrum P x with h0 | ⟨φ,he⟩
  · refine ⟨Classical.arbitrary J, ?_⟩
    rw [h0,h0,← P.price_binaryDiagonal_eq,h0,zero_mul,zero_add]
  obtain ⟨j,_,hj⟩ := ordinary_sum_logb_le φ T h (P.diagonal_nonneg (Finset.univ.image x))
  refine ⟨j,?_⟩
  rw [he,he]
  exact hj

theorem add {D : I → Type} [∀ i, Fintype (D i)] (U V : (∀ i, D i) → K) :
    P.price ⟨D,inferInstance,U+V⟩ x ≤
      max (P.price ⟨D,inferInstance,U⟩ x) (P.price ⟨D,inferInstance,V⟩ x) +
        P.diagonal (Finset.univ.image x) := by
  obtain ⟨j,hj⟩ := summand P x ![U,V]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Fintype.card_fin,
    Nat.cast_succ,Nat.cast_zero,zero_add,show (1:ℝ)+1=2 by norm_num,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one] at hj
  apply hj.trans
  apply add_le_add_left
  fin_cases j
  · exact le_max_left ..
  · exact le_max_right ..

end Cost
end PrimeBounds
