/- Adapted from OpenAI/math, OAI.LinearAlgebra.SpectralBooks.IntervalWireBounds
and SiteTensor.IntervalGenerators, Apache-2.0. Modified for a one-sided
price estimate on any new generator. See THIRD_PARTY.md. -/
import TensorFrontier.StarPowers
import OAI.LinearAlgebra.SpectralBooks.IntervalWireBounds

/-!
# A one-sided spectral extension lemma

If every power of a new product has contraction cost at most the
corresponding multiple of L, a single extension of the old point has
price at most L on that product. Unlike interval interpolation, we
need equality only on the old products and full diagonals.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.Format
open GraphPrice
variable {n d m : ℕ} {F : Type*} [Field F]
open OAI.MatrixMultiplication

section
universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

set_option maxHeartbeats 800000 in
private theorem interval_contraction_split
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (A B : NonzeroProduct.{v} (Option I) K) (X : NonzeroProduct.{v} I K) (m n k : ℕ) :
    classContractionPrice φ (classOfProduct
      (intervalEval embedOldProduct A B intervalFullBinary (X, m, n, k))) =
      logPoint φ X + classContractionPrice φ (classOfProduct (m • A + n • B)) + (k : ℝ) := by
  let P := embedOldProduct X + (m • A + n • B)
  have he : intervalEval embedOldProduct A B intervalFullBinary (X, m, n, k) =
      k • intervalFullBinary + P := by
    change (embedOldProduct X + m • A + n • B) + k • intervalFullBinary = _
    rw [add_comm _ (k • intervalFullBinary), add_assoc (embedOldProduct X)]
  have hd : classOfProduct (k • intervalFullBinary + P) =
      (((2 ^ k : ℕ) : TensorClass.{v} (Option I) K)) * classOfProduct P := by
    change (2 : TensorClass.{v} (Option I) K)^k * _ = _
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [he, hd, classContractionPrice_natCast_mul φ (pow_pos (by decide : 0 < 2) _) P.toMul.property]
  rw [show classContractionPrice φ (classOfProduct P) = _ from
    classContractionPrice_embedOldProduct_add φ X (m • A + n • B)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact add_comm _ _


end

variable {I : Type} [Fintype I] [Nonempty I]

theorem extension (φ : Point F I) (A : NonzeroProduct.{0} (Option I) F) (L : ℝ) (hL : 0 ≤ L)
    (bound : ∀ s : ℕ, classContractionPrice φ (classOfProduct (s • A)) ≤ s*L) :
    ∃ ψ : Point F (Option I), (∀ X, logPoint ψ (embedOldProduct X) = logPoint φ X) ∧
      logPoint ψ A ≤ L := by
  let D : NonzeroProduct.{0} (Option I) F := intervalFullBinary
  let E := intervalEval embedOldProduct A 0 D
  let target := intervalTarget (logPoint φ) L 0
  let G : AddSubmonoid (IntervalMonomial (NonzeroProduct.{0} I F)) :=
    { carrier := {x | x.2.1 = 0}
      zero_mem' := rfl
      add_mem' := by
        intro x y hx hy
        change x.2.1 + y.2.1 = 0
        rw [show x.2.1 = 0 from hx,show y.2.1 = 0 from hy] }
  let u : IntervalMonomial (NonzeroProduct.{0} I F) := (0,0,0,1)
  have upper (x) : classContractionPrice φ (classOfProduct (E x)) ≤ target x := by
    obtain ⟨X,m,n,k⟩ := x
    unfold E D
    rw [interval_contraction_split]
    simp only [smul_zero,add_zero,target,intervalTarget,mul_zero]
    exact add_le_add_left (add_le_add_right (bound m) (logPoint φ X)) (k:ℝ)
  have sharp (x) (hx : x ∈ G) : target x ≤ classContractionPrice φ (classOfProduct (E x)) := by
    obtain ⟨X,m,n,k⟩ := x
    change m = 0 at hx
    subst m
    unfold E D
    rw [interval_contraction_split]
    simp [target,intervalTarget,zero_cost]
  have nneg (x) : 0 ≤ target x := by
    change 0 ≤ logPoint φ x.1 + _ * L + _ * 0 + _
    have := spectralLogHom_nonneg unit_le_nonzeroClass φ x.1
    positivity
  have normalized (ψ : Point F (Option I)) : logPoint ψ (E u) = 1 := by
    rw [show E u = D by simp [E,u,intervalEval]]
    change Real.logb 2 (ψ.val 2 : ℝ) = 1
    rw [show ψ.val 2 = 2 from map_ofNat (normalizedSpectrum.toRingHom ψ) 2]
    exact Real.logb_self_eq_one (by norm_num)
  obtain ⟨ψ,hψ,hG⟩ := spectral_extension_of_contraction_bounds E target G
    (fun x => classContractionPrice φ (classOfProduct x))
    (fun h => classContractionPrice_mono φ h) upper sharp nneg
    (classContractionPrice_ordinary_sum φ) u rfl (by simp [target,intervalTarget,u]) normalized
  refine ⟨ψ,fun X => ?_,?_⟩
  · simpa [E,target,intervalEval,intervalTarget] using hG (X,0,0,0) rfl
  · simpa [E,target,intervalEval,intervalTarget] using hψ (0,1,0,0)

end TensorFrontier.Format
