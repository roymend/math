import OAI.LinearAlgebra.SpectralBooks.GridPriceRealization
import OAI.LinearAlgebra.SpectralBooks.Theorem

/-!
# A relative form of finite doubling

We use the finite selection theorem of OpenAI, family 379. The realization
and the conversion from book factors to placed diagonals adapt
GridPriceRealization and GridDiagonalFormat of openai/math (Apache-2.0).
The left list can include an arbitrary extra set of old points.
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]

namespace Double
variable {B C : Type} [Fintype B] [Fintype C]

/-- Realize a selected additive price at half scale. -/
theorem half {I : Type} [Fintype I] [Nontrivial I]
    {g : NonzeroProduct.{0} I K →+ ℝ} (hg : IsSpectralPrice unit_le_nonzeroClass g) :
    ∃ (Z : Type) (_ : MetricSpace Z) (Q : SpectralPlacementPrices K Z) (p : I → Z),
      ∀ T : Raw.{0} I K, 2 * Q.price T p = classPrice g (ofRaw T) := by
  have hrep : ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → _)) (c : ℝ),
      0 ≤ c ∧ ∀ T : Raw.{0} I K, 2 * rawLogPrice φ c T = classPrice g (ofRaw T) := by
    rcases hg with rfl | ⟨φ, c, hc, rfl⟩
    · exact ⟨(spectrum_nonempty I K).to_subtype.some, 0, le_rfl, fun _ ↦ by simp [rawLogPrice]⟩
    · refine ⟨φ, c/2, by positivity, fun T ↦ ?_⟩
      rw [classPrice_scaled_log, rawLogPrice]
      ring
  obtain ⟨φ, c, hc, hφ⟩ := hrep
  obtain ⟨Z, m, P, j, _, _, he⟩ := exists_metric_price_realization φ c hc
  refine ⟨Z, m, P, j, fun T ↦ ?_⟩
  have h := he T id
  rw [← hφ]
  rw [show P.price T j = _ from h, rawLogPrice, rawLogPrice,
    ofRaw_eq_iff.mpr (Raw.group_id_equivalent T)]

abbrev Label (B C : Type) := BookSite B C ⊕ C

def left : Unit ⊕ B → Label B C
  | .inl u => .inl (.inl u)
  | .inr b => .inl (.inr (.inl b))

def right : Unit ⊕ C → Label B C
  | .inl u => .inl (.inl u)
  | .inr c => .inl (.inr (.inr c))

omit [Fintype B] [Fintype C] in
theorem left_inj : Function.Injective (@left B C) := by
  rintro (u | b) (v | d) h <;> simp_all [left]

theorem left_class :
    ofRaw ((Raw.diagonal (Unit ⊕ B) K (Fin 2)).group (@left B C)) =
      ofRaw ((privateDiagonal K B).leftRaw C C) := by
  let σ := @left B C
  let T := (Raw.diagonal (Unit ⊕ B) K (Fin 2)).group σ
  let U := Raw.withTrivial C (bookRaw (placeB C (privateDiagonal K B).coeff))
  let e (i : Label B C) : T.Leg i ≃ U.Leg i := by
    rcases i with ((u | (b | c)) | o)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inl u) (fun _ h ↦ left_inj h)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inr b) (fun _ h ↦ left_inj h)
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, left])
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, left])
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let z (i : Unit ⊕ B) : Fin 2 := x (σ i) ⟨i, rfl⟩
  change (Raw.diagonal (Unit ⊕ B) K (Fin 2)).coeff z = diagonalCoeff (z (.inl ())) (fun b ↦ z (.inr b))
  rw [Raw.diagonal_coeff_at (.inl ()), diagonalCoeff]
  have hiff : (∀ i, z i = z (.inl ())) ↔ ∀ b, z (.inr b) = z (.inl ()) := by
    constructor
    · exact fun h b ↦ h (.inr b)
    · rintro h (⟨⟩ | b)
      · rfl
      · exact h b
  by_cases h : ∀ b, z (.inr b) = z (.inl ())
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun ht ↦ h (hiff.mp ht)), ite_eq_right h]

theorem joint_class :
    ofRaw ((Raw.diagonal (BookSite B C) K (Fin 2)).group (Sum.inl (β := C))) =
      ofRaw (jointRaw K B C C) := by
  apply (ofRaw_eq_iff.mpr (Raw.group_inl_equivalent _ _)).trans
  exact ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.2,
    Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.1⟩

theorem congrPrice {I : Type} [Fintype I] [Nonempty I] (P : SpectralPlacementPrices K X)
    {T V : Raw.{0} I K} (he : ofRaw T = ofRaw V) (x : I → X) :
    P.price T x = P.price V x := by
  obtain ⟨g, _, hg⟩ := P.exists_spectralPrice_of_placement x
  rw [hg, hg, he]

theorem private_price (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y)
    (x y z : Label B C → X) (p : Label B C → Y)
    (hl : ∀ r : PrivateData K B, let T := r.leftRaw C C
       2 * Q.price T p = P.price T x + P.price T y + P.price T z)
    (hr : ∀ r : PrivateData K C, let T := r.rightRaw C B
       2 * Q.price T p = P.price T x + P.price T y + P.price T z)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (f : I → Label B C)
    (hf : (∀ i, ∃ j, f i = left j) ∨ (∀ i, ∃ j, f i = right j)) :
    2 * Q.price T (p ∘ f) = P.price T (x ∘ f) + P.price T (y ∘ f) + P.price T (z ∘ f) := by
  rw [Q.group, P.group, P.group, P.group]
  by_cases hT : (T.group f).coeff = 0
  · simp only [Q.zero_tensor _ hT, P.zero_tensor _ hT, mul_zero, add_zero]
  have sub (j : Label B C) (h : ∀ i, f i ≠ j) : Subsingleton ((T.group f).Leg j) :=
    (fiberEmptyEquiv f T.Leg j h).injective.subsingleton
  rcases hf with h|h
  · obtain ⟨r, er⟩ := exists_privateData_left_of_subsingleton (T.group f) hT
      (fun c => sub _ (by intro i; obtain ⟨j,hj⟩ := h i; cases j <;> simp [hj,left]))
      (fun c => sub _ (by intro i; obtain ⟨j,hj⟩ := h i; cases j <;> simp [hj,left]))
    change ofRaw (r.leftRaw C C) = _ at er
    simp only [congrPrice Q er.symm, congrPrice P er.symm]
    exact hl r
  · obtain ⟨r, er⟩ := exists_privateData_right_of_subsingleton (T.group f) hT
      (fun b => sub _ (by intro i; obtain ⟨j,hj⟩ := h i; cases j <;> simp [hj,right]))
      (fun c => sub _ (by intro i; obtain ⟨j,hj⟩ := h i; cases j <;> simp [hj,right]))
    change ofRaw (r.rightRaw C B) = _ at er
    simp only [congrPrice Q er.symm, congrPrice P er.symm]
    exact hr r

end Double
end PrimeBounds
