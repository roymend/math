import TensorFrontier.BoxUniform
import TensorFrontier.Dyadic

/-!
# Comparing the alphabet and the circuit size on a logarithmic scale
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]
open Placement
variable {a : Fin k → ℕ} {γ b H' C₀ : ℝ}

def lg (q : ℕ) := Real.logb 2 q

theorem log_mono {x y : ℕ} (hx : 0 < x) (le : x ≤ y) : lg x ≤ lg y :=
  Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast le)

theorem log_power (t n : ℕ) : lg (t^n) = n * lg t := by
  rw [lg,Nat.cast_pow,Real.logb_pow]
  rfl

theorem log_two : lg 2 = 1 := by
  norm_num [lg,Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem large_log {a C : ℝ} (pos : 0 < a) :
    ∃ M, ∀ t : ℕ, M ≤ t → 2 + C*Real.sqrt (lg t) < a*lg t := by
  obtain ⟨n,h⟩ := exists_nat_gt (((C+2)/a)^2)
  refine ⟨2^n+2,fun t ht => ?_⟩
  have two : lg 2 ≤ lg t := log_mono (by decide) ((Nat.le_add_left _ _).trans ht)
  rw [log_two] at two
  have high := log_mono (show 0 < (2:ℕ)^n by positivity) (show 2^n ≤ t by omega)
  rw [log_power,log_two,mul_one] at high
  have root : 1 ≤ Real.sqrt (lg t) := Real.le_sqrt_of_sq_le (by simpa using two)
  have le := (div_lt_iff₀ pos).mp (Real.lt_sqrt_of_sq_lt (h.trans_le high))
  have strong := mul_lt_mul_of_pos_right le (by linarith : 0 < Real.sqrt (lg t))
  rw [mul_right_comm (Real.sqrt _) a _,← pow_two,Real.sq_sqrt (by linarith)] at strong
  linarith

theorem small_size (pos : 0 < q) (hb : 0 ≤ b) (small : (s:ℝ) ≤ (q:ℝ)^b) :
    lg (2*s+1) ≤ 2+b*lg q := by
  have one : 1 ≤ (q:ℝ)^b := Real.one_le_rpow (by exact_mod_cast pos) hb
  have le : (↑(2*s+1 : ℕ):ℝ) ≤ (2:ℝ)^2 * (q:ℝ)^b := by
    push_cast
    linarith
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) le
  have e : Real.logb 2 2 = 1 := by simpa only [lg,Nat.cast_ofNat] using log_two
  rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_pow,e,
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h
  simpa [lg] using h

theorem support_size {B : ℕ} (pos : 0 < q)
    (le : (q:ℝ)^H' ≤ ↑((t^W)^(B+3*k) : ℕ)) :
    H'*lg q ≤ ((B:ℝ)+3*k)*W*lg t := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) le
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h
  change H'*lg q ≤ lg ((t^W)^(B+3*k)) at h
  rw [log_power,log_power] at h
  push_cast at h
  rwa [mul_assoc]

theorem scales (k L W M : ℕ) (hl : 0 < L) (hw : 0 < W) :
    ∃ N : ℕ, ∀ q ≥ N, ∃ t : ℕ, M ≤ t ∧ 2 ≤ t ∧
      (t^W)^L ≤ q ∧ q ≤ (t^W)^(L+1) ∧ L+2 ≤ t^W ∧
      (t^W)^((k+1)*(L+1)) < 2^(t^W) := by
  obtain ⟨B,hB⟩ := large_enough k L
  obtain ⟨N,hN⟩ := Hom.dyadic (W*L) (B+M+2) (by positivity)
  refine ⟨N,fun q hq => ?_⟩
  obtain ⟨p,big,lo,hi⟩ := hN q hq
  have hc := hB ((2^p)^W) ((show B ≤ 2^p by omega).trans (Nat.le_pow hw))
  refine ⟨2^p,by omega,by omega,by rwa [← pow_mul],hi.trans ?_,hc⟩
  rw [← pow_mul (2^p) W (L+1),Nat.mul_succ W]
  exact Nat.pow_le_pow_right (by positivity) (by omega)


end TensorFrontier.Robust
