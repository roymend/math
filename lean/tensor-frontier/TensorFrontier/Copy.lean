import OAI.Hierarchy.FixedCutFamilyForcing
import OAI.LinearAlgebra.SpectralBooks.SpectralDiagonal

/-!
# From a common label to a lower price bound

The single-site step is the input **CopyLaw** below. Its two endpoint
identities specify the original array and the direct sum of its slices in
the tensor semiring. There is no hypothesis about weighted graph tensors.
-/

noncomputable section
open OAI OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.State

variable {F X : Type} [Field F] [MetricSpace X] {I : Type} [Fintype I]

def slice {q : ℕ} (T : (I → Fin q) → F) (a : I) (j : Fin q)
    (y : I → Fin q) : F := if y a = j then T y else 0

def array {q : ℕ} (T : (I → Fin q) → F) : Raw.{0} I F :=
  ⟨fun _ => Fin q, inferInstance, T⟩

/-- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*,
Proposition 5.2, applied to a literal coordinate shared by two indices.
For each superset S of the two indices take U S to be T with this label
also appended at all remaining sites of S. When S is full this is the
direct sum in §2. Extra copies of already available labels are local. -/
def CopyLaw (P : SpectralPlacementPrices F X) : Prop :=
  ∀ {D : Type} [Fintype D] [Nontrivial D] (x : D ↪ X)
    {q : ℕ} (_ : 0 < q) (T : (D → Fin q) → F) (_ : T ≠ 0)
    (a b : D) (_ : a ≠ b) (_ : ∀ y, T y ≠ 0 → y a = y b),
    ∃ U : Finset D → Raw.{0} D F,
      U {a,b} = array T ∧ (U univ).coeff ≠ 0 ∧
      ofRaw (U univ) = ∑ j : Fin q, ofRaw (array (slice T a j)) ∧
      ∀ S, {a,b} ⊆ S → ∀ z ∉ S,
        P.price (U (insert z S)) x ≤ P.price (U S) x +
          (P.diagonal ((insert z S).map x) - P.diagonal (S.map x)) * Real.logb 2 q

omit [Fintype I] in
private theorem telescope {A : Finset I} (p d : Finset I → ℝ) (w : ℝ)
    (step : ∀ S, A ⊆ S → ∀ z ∉ S, p (insert z S) ≤ p S + (d (insert z S) - d S) * w)
    (B : Finset I) (h : A ⊆ B) : p B ≤ p A + (d B - d A) * w := by
  suffices ∀ C, p (A ∪ C) ≤ p A + (d (A ∪ C) - d A) * w by
    simpa only [union_eq_right.mpr h] using this B
  intro C
  induction C using Finset.induction_on with
  | empty => simp
  | insert z S _ ih =>
    rw [union_insert]
    by_cases hz : z ∈ A ∪ S
    · rwa [insert_eq_of_mem hz]
    · linarith [step (A ∪ S) subset_union_left z hz]

variable [Nontrivial I] (P : SpectralPlacementPrices F X) (x : I ↪ X)

theorem price_nonnegative {q : ℕ} (T : (I → Fin q) → F) (ht : T ≠ 0) :
    0 ≤ P.price (array T) x := by
  obtain ⟨φ,hφ⟩ := P.normalized x
  rw [hφ _ ht]
  have h : (1 : ℝ) ≤ (φ.val (ofRaw (array T)) : ℝ) := by
    exact_mod_cast coeffValue_one_le (A := fun _ : I => Fin q) φ ht
  exact mul_nonneg (P.diagonal_pos x).le (Real.logb_nonneg (by norm_num) h)

/-- A shared coordinate costs its full wire length in addition to the
smallest slice price. In particular the slices need not be isomorphic. -/
theorem shared_lower (copy : CopyLaw P) {q : ℕ} (hq : 0 < q) (T : (I → Fin q) → F)
    (ht : T ≠ 0) (a b : I) (hab : a ≠ b) (agree : ∀ y, T y ≠ 0 → y a = y b)
    (hn : ∀ j, slice T a j ≠ 0) (L : ℝ)
    (lo : ∀ j, L ≤ P.price (array (slice T a j)) x) :
    L + dist (x a) (x b) * Real.logb 2 q ≤ P.price (array T) x := by
  obtain ⟨U,start,ne,blocks,step⟩ := copy x hq T ht a b hab agree
  have up := telescope (fun S => P.price (U S) x) (fun S => P.diagonal (S.map x))
    (Real.logb 2 q) step _ (subset_univ _)
  rw [start, map_insert, map_singleton, P.diagonal_pair] at up
  let δ := P.price (Raw.diagonal I F (Fin 2)) x
  have hδ : 0 ≤ δ := (P.diagonal_pos x).le
  have hfull : P.diagonal (univ.map x) = δ := by
    rw [map_eq_image, ← P.price_binaryDiagonal_eq]
  rw [hfull] at up
  obtain ⟨φ,hφ⟩ := P.normalized x
  let f (j : Fin q) := φ.val (ofRaw (array (slice T a j)))
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  obtain ⟨j,hj⟩ := Finite.exists_min f
  have pos : 0 < (f j : ℝ) := by
    have h : (1 : ℝ) ≤ (f j : ℝ) := by
      exact_mod_cast coeffValue_one_le (A := fun _ : I => Fin q) φ (hn j)
    exact zero_lt_one.trans_le h
  have hsum : (q:ℝ) * (f j : ℝ) ≤ (φ.val (ofRaw (U univ)) : ℝ) := by
    rw [blocks]
    change _ ≤ ((normalizedSpectrum.toRingHom φ (∑ k, ofRaw (array (slice T a k)))) : ℝ)
    rw [map_sum]
    have h : (q : ℝ≥0) * f j ≤ ∑ k, f k := calc
      _ = ∑ _k : Fin q, f j := by simp
      _ ≤ _ := sum_le_sum fun k _ => hj k
    exact_mod_cast h
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have bound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (mul_pos hq' pos) hsum
  rw [Real.logb_mul hq'.ne' pos.ne'] at bound
  have base := lo j
  rw [hφ _ (hn j)] at base
  rw [hφ _ ne] at up
  change L ≤ δ * Real.logb 2 (f j : ℝ) at base
  change δ * _ ≤ _ at up
  linarith [mul_le_mul_of_nonneg_left bound hδ]

end TensorFrontier.State
