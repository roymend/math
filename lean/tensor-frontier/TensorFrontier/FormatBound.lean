import TensorFrontier.OddUpper
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPlacement

/-! # Bounding grouped prices by the supremum over formats -/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.Format
open GraphPrice
variable {n d m : ℕ} {F : Type*} [Field F]

def rates (F : Type*) [Field F] (k : ℕ) : Set ℝ :=
  {v : ℝ | ∃ (d : ℕ) (n : Fin k → ℕ) (T : ArrayTensor F (fun i => Fin (n i))),
    2 ≤ d ∧ (∀ i, n i ≤ d) ∧ (∃ x, T x ≠ 0) ∧ v = T.exponent d}

variable [NeZero n] [Nontrivial (Fin n)]

theorem rates_bdd (F : Type*) [Field F] (n : ℕ) [NeZero n] [Nontrivial (Fin n)] :
    BddAbove (rates F n) := by
  refine ⟨n,?_⟩
  rintro _ ⟨d,a,T,hd,ha,ht,rfl⟩
  obtain ⟨X,mX,p,_,h,price⟩ := exponent_star T hd ha ht
  let := mX
  obtain ⟨i,j,hle,hmax⟩ := h.diameter (NeZero.pos n)
  exact (price (p i)).trans ((sum_le_sum (fun k _ => (hmax k i).trans hle)).trans_eq (by simp))

abbrev Square (F : Type*) (n d : ℕ) := ArrayTensor F (fun _ : Fin n => Fin d)

theorem rate_le (T : Square F n d) (hd : 2 ≤ d) (h : ∃ x, T x ≠ 0) :
    T.exponent d ≤ sigma F n :=
  le_csSup (rates_bdd F n) ⟨d,fun _ => d,T,hd,fun _ => le_rfl,h,rfl⟩

theorem sigma_nonneg (F : Type*) [Field F] (n : ℕ) [NeZero n] [Nontrivial (Fin n)] :
    0 ≤ sigma F n := by
  let T : Square F n 2 := fun _ => 1
  refine le_trans ?_ (rate_le T le_rfl ⟨fun _ => 0,one_ne_zero⟩)
  apply ArrayTensor.exponent_lower
  intro s r hs hr _
  exact div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hr)) (by positivity)

omit [NeZero n] [Nontrivial (Fin n)] in
theorem uniform (U : Raw.{0} (Option (Fin n)) F) (h0 : Fintype.card (U.Leg none) = 1)
    (h : ∀ i, Fintype.card (U.Leg (some i)) = d) :
    ∃ T : Square F n d, ofRaw U = ofRaw ((body T).group some) := by
  let e (i : Fin n) := (Fintype.equivFinOfCardEq (h i)).symm
  let z : PUnit.{1} ≃ U.Leg none := Fintype.equivOfCardEq (by rw [h0];simp)
  let T : Square F n d := fun x =>
    U.coeff (Equiv.piOptionEquivProd.symm (z PUnit.unit, fun i => e i (x i)))
  refine ⟨T,?_⟩
  rw [← ofRaw_embedOld_eq_group_some]
  let f (i : Option (Fin n)) : (body T).embedOld.Leg i ≃ U.Leg i := by
    cases i with
    | none => exact z
    | some j => exact e j
  symm
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent f
  intro x
  change U.coeff (Equiv.piOptionEquivProd.symm (z PUnit.unit, fun i => e i (x (some i)))) = _
  apply congrArg U.coeff
  funext i
  cases i <;> rfl

theorem log_le {J : Type} [Fintype J] [Nonempty J] (φ : Point F J) (p : Fin n → J)
    (T : Square F n d) (hd : 2 ≤ d) :
    rawLogPrice φ 1 ((body T).group p) ≤ Real.logb 2 d * sigma F n := by
  have hpos : 0 < Real.logb 2 d := Real.logb_pos (by norm_num) (by exact_mod_cast hd)
  have hn := sigma_nonneg F n
  by_cases ht : ∃ x, T x ≠ 0
  · let X := groupMulHom p (ofRaw (body T))
    have xne : X ≠ 0 := by
      change ofRaw ((body T).group p) ≠ 0
      rw [ne_eq,ofRaw_eq_zero_iff]
      exact ((body T).group_ne_zero_iff p).mpr (fun e => ht.choose_spec (congrFun e _))
    have u : (φ.val X : ℝ) ≤ SiteTensor.asymptoticRank (ofRaw (body T)) :=
      (spectral_value_le_asymptoticRank φ X).trans (group_asymptoticRank_le F p (ofRaw (body T)))
    rw [rawLogPrice,one_mul]
    have hb := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (NNReal.coe_pos.mpr (spectral_value_pos φ xne)) u
    rw [rank_rpow T hd ht,Real.logb,Real.logb,Real.log_rpow (by positivity),mul_div_assoc] at hb
    rw [mul_comm (Real.logb _ _)]
    exact hb.trans (mul_le_mul_of_nonneg_right (rate_le T hd ht) hpos.le)
  · push Not at ht
    rw [rawLogPrice_zero φ 1 _ (by funext x;exact ht _)]
    positivity

theorem single_dummy (φ : Point F (Option (Fin n))) (U : Raw.{0} (Option (Fin n)) F)
    (h0 : Fintype.card (U.Leg none) = 1) (h : ∀ i, Fintype.card (U.Leg (some i)) = d)
    (hd : 2 ≤ d) : rawLogPrice φ 1 U ≤ Real.logb 2 d * sigma F n := by
  obtain ⟨T,ht⟩ := uniform U h0 h
  rw [rawLogPrice,ht]
  exact log_le φ some T hd

end TensorFrontier.Format
