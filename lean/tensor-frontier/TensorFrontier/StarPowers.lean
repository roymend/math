import TensorFrontier.FormatBound
import OAI.LinearAlgebra.SpectralBooks.IntervalPlacement
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower

/-!
# A star with one isolated old site

Every power has a representative with exactly the required local
dimensions. Contracting its center therefore gives a feasible tensor.
The isolated site will record a midpoint of two other sites.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.Format
open GraphPrice
variable {n d m : ℕ} {F : Type*} [Field F]
abbrev Old (n : ℕ) := Option (Fin n)
abbrev Supply (F : Type*) [Field F] (n : ℕ) := NonzeroProduct.{0} (Option (Old n)) F

def supply (F : Type*) [Field F] (S : Finset (Fin n)) : Supply F n :=
  ∑ i ∈ S, intervalWire F (some i)

def spoke (F : Type*) [Field F] (i : Fin n) (d : ℕ) :=
  (Raw.diagonal (Fin 2) F (Fin d)).group (J := Option (Old n)) ![none,some (some i)]

theorem spoke_card (F : Type*) [Field F] (i : Fin n) (d : ℕ) (j : Old n) :
    Fintype.card ((spoke F i d).Leg (some j)) = if j = some i then d else 1 := by
  let p : Fin 2 → Option (Old n) := ![none,some (some i)]
  let e : (spoke F i d).Leg (some j) ≃ ({u : Fin 2 // p u = some j} → Fin d) := Equiv.refl _
  rw [Fintype.card_congr e]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_subtype]
  have hu : (univ : Finset (Fin 2)) = {0,1} := by decide
  by_cases e : j = some i
  · rw [ite_eq_left e]
    have hu' : univ.filter (fun u => p u = some j) = {1} := by
      ext u; fin_cases u <;> simp [p,e]
    rw [hu',card_singleton,pow_one]
  · simp [hu,p,Ne.symm e,e]

theorem powered (F : Type*) [Field F] (S : Finset (Fin n)) (s : ℕ) :
    ∃ T : Raw.{0} (Option (Old n)) F,
      ofRaw T = classOfProduct (s • supply F S) ∧
      Fintype.card (T.Leg (some none)) = 1 ∧
      ∀ i, Fintype.card (T.Leg (some (some i))) = if i ∈ S then 2^s else 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Raw.diagonal _ F (Fin 1),?_,Fintype.card_fin 1,fun i => ?_⟩
    · simp only [supply,sum_empty,smul_zero,ofRaw_diagonal_fin_eq_natCast,Nat.cast_one];rfl
    · simp only [notMem_empty,↓reduceIte]; exact Fintype.card_fin 1
  | @insert i S hi ih =>
    obtain ⟨U,hU,h0,h⟩ := ih
    let V := spoke F i (2^s)
    have hdim (j : Old n) : Fintype.card ((V.mul U).Leg (some j)) =
        (if j = some i then 2^s else 1)*Fintype.card (U.Leg (some j)) := by
      change Fintype.card (V.Leg (some j) × U.Leg (some j)) = _
      rw [Fintype.card_prod,spoke_card]
    refine ⟨V.mul U,?_,by rw [hdim,h0];simp,fun j => ?_⟩
    · rw [ofRaw_mul,hU,show supply F (insert i S) = intervalWire F (some i) + supply F S from
        sum_insert hi,smul_add]
      unfold V spoke
      rw [ofRaw_group_diagonal_fin_pow]
      rfl
    · rw [hdim,h]
      by_cases he : j = i
      · subst j; simp [hi]
      simp [he]

theorem zero_cost {I : Type} [Fintype I] [Nonempty I] (φ : Point F I) :
    classContractionPrice φ (classOfProduct (0 : NonzeroProduct.{0} (Option I) F)) = 0 := by
  let i := Classical.ofNonempty (α := I)
  simpa using contractionPrice_intervalWires_equal φ i i 0

variable [NeZero n] [Nontrivial (Fin n)]

theorem supply_bound (φ : Point F (Old n)) (s : ℕ) :
    classContractionPrice φ (classOfProduct (s • supply F (univ : Finset (Fin n)))) ≤
      s * sigma F n := by
  by_cases he : s = 0
  · simp [he,zero_cost]
  obtain ⟨T,hT,h0,h⟩ := powered F (univ : Finset (Fin n)) s
  rw [← hT]
  change contractionPrice φ T ≤ _
  apply ciSup_le
  intro ξ
  have hb : 2 ≤ 2^s := Nat.one_lt_pow he (by decide)
  have hh := single_dummy φ (T.contractNew ξ) h0 (d := 2^s)
    (fun i => by simpa using! h i) hb
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one
    (by norm_num : (1:ℝ) < 2),mul_one] using hh

end TensorFrontier.Format
