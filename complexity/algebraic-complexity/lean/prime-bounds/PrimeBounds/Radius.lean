import OAI.LinearAlgebra.SpectralBooks.SpineRadial
import OAI.LinearAlgebra.SpectralBooks.StudentQuantile
import OAI.LinearAlgebra.SpectralBooks.GaussianTest

/-!
# Radial estimates for a shared label
The Gaussian normalizations are those in the OpenAI spectral books development.
-/
noncomputable section
open OAI.LinearAlgebra.SpectralBooks
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace PrimeBounds
namespace Radius


theorem mean_mul {n : ℕ} (hn : 0 < n) : chiMean n * chiMean (n+1) = n := by
  have h : 0 < (n:ℝ) := by positivity
  have hn1 := chiNormalizer_pos (Nat.succ_pos n)
  have hn0 := chiNormalizer_pos hn
  suffices hrec : chiNormalizer (n+1+1) = n * chiNormalizer n by
    unfold chiMean
    rw [hrec]
    field_simp
  unfold chiNormalizer
  push_cast
  rw [show -((n:ℝ)+1+1)/2 = -n/2-1 by ring,
    Real.rpow_sub (by norm_num : (0:ℝ)<1/2), Real.rpow_one,
    show ((n:ℝ)+1+1)/2 = n/2+1 by ring, Real.Gamma_add_one (by positivity)]
  ring

theorem mean_le {n : ℕ} (hn : 0 < n) : chiMean n ≤ Real.sqrt n := by
  let m := chiMean n
  have h1 := integrable_chiDensity hn
  have h2 := integrable_mul_chiDensity hn
  have h3 := integrable_mul_chiDensity (Nat.succ_pos n)
  have h : (0:ℝ) ≤ ∫ x, m * (x * chiDensity (n+1) x) -
      2*m * (x * chiDensity n x) + m^2 * chiDensity n x := by
    apply integral_nonneg
    intro x
    dsimp only [m]
    rw [← mul_assoc, mul_comm (chiMean n) x,mul_assoc,← chiDensity_sizeBias hn]
    convert! mul_nonneg (sq_nonneg (x-chiMean n)) (chiDensity_nonneg hn x) using 1
    ring
  rw [integral_add ((h3.const_mul m).sub' (h2.const_mul _)) (h1.const_mul _),
    integral_sub (h3.const_mul m) (h2.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_mul_chiDensity (Nat.succ_pos n),
    integral_mul_chiDensity hn,integral_chiDensity hn] at h
  dsimp only [m] at h
  rw [mean_mul hn] at h
  apply Real.le_sqrt_of_sq_le
  linarith

theorem normal_lower {s : ℝ} (hs : 0 ≤ s) :
    1/2 - s * (Real.sqrt (2 * Real.pi))⁻¹ ≤ normalTail s := by
  have hint (t : ℝ) : normalTail t = ∫ x in Ioi t, gaussianPDFReal 0 1 x := by
    rw [normalTail, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  have h := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := s)
    (integrable_gaussianPDFReal 0 1).integrableOn (integrable_gaussianPDFReal 0 1).integrableOn
  rw [← hint,← hint,normalTail_zero, intervalIntegral.integral_of_le hs] at h
  have ub : (∫ x in Ioc (0:ℝ) s, gaussianPDFReal 0 1 x) ≤
      ∫ _ : ℝ in Ioc (0:ℝ) s, (Real.sqrt (2 * Real.pi))⁻¹ := by
    apply setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ioc
    intro x _
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hs,sub_zero,smul_eq_mul] at ub
  linarith

theorem student_lower {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    1/2 - r * (Real.sqrt (2*Real.pi))⁻¹ * chiMean n ≤
      studentTail n (Real.sqrt n * r) := by
  have h0 : 0 < Real.sqrt (n:ℝ) := by positivity
  unfold studentTail
  rw [mul_div_cancel_left₀ _ h0.ne']
  have e := integral_mono
    (((integrable_chiDensity hn).const_mul (1/2:ℝ)).sub'
      ((integrable_mul_chiDensity hn).const_mul (r * (Real.sqrt (2*Real.pi))⁻¹)))
    (integrable_chiDensity_mul_normalTail hn r)
  simp only [integral_sub ((integrable_chiDensity hn).const_mul _) ((integrable_mul_chiDensity hn).const_mul _),
    integral_const_mul,integral_chiDensity hn,integral_mul_chiDensity hn,mul_one] at e
  apply e
  intro x
  by_cases hx : 0 < x
  · convert! mul_le_mul_of_nonneg_left (normal_lower (mul_nonneg hr hx.le)) (chiDensity_nonneg hn x) using 1
    ring
  · simp [chiDensity,chiKernel,Set.indicator_of_notMem (show x ∉ Ioi 0 from hx)]

end Radius
end PrimeBounds
