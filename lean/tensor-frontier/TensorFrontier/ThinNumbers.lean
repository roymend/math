import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Rational inequalities for the thin polygon argument

All decimal constants are exact elements of ℝ. Three linear bounds for
the radical suffice in place of differentiating the auxiliary function.
-/
noncomputable section
namespace TensorFrontier.Polygon.Thin
variable {p h a b x q : ℝ}

private theorem small_line (hp : 0 ≤ p) (hp' : p ≤ 0.14)
    (hx : x^2 ≤ 0.21+p^2) :
    0.078+0.55*p < (1-p)*(1+p-2*x) := by
  have k := mul_nonneg hp (sub_nonneg.mpr hp')
  have t : x ≤ 0.4583+0.15*p := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ 1-p by linarith)]

private theorem large_line (hp : 0.14 ≤ p) (hp' : p ≤ 0.232)
    (hx : x^2 ≤ 0.21+p^2) :
    0.156 < (1-p)*(1+p-2*x) := by
  have k := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp')
  have t : x ≤ 0.42675+0.375*p := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ 1-p by linarith)]

private theorem tighter_line (hp : 0.14 ≤ p) (hp' : p ≤ 0.232)
    (hx : x^2 ≤ 0.196+p^2) :
    0.178 < (1-p)*(1+p-2*x) := by
  have k := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp')
  have t : x ≤ 0.4103+0.386*p := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ 1-p by linarith)]

private def E (h : ℝ) := 0.2 - 20/11*h^2

private theorem small_tangent (hp : 0 ≤ p) (hp' : p ≤ 0.14) (hh : 0 ≤ h)
    (hh' : h ≤ 0.34) (he : 0 ≤ E h) (ha : a^2 ≤ E h*(E h+2*p)) :
    a^2+2*h*a ≤ 0.078+0.55*p := by
  have ha' : a ≤ 13*(E h)/12+2*p/3 := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith only [ha,sq_nonneg (5*E h/12-2*p/3)]
  have h1 : a^2+2*h*a ≤ E h*(E h+2*p)+2*h*(13*E h/12+2*p/3) := by
    linarith only [ha,mul_le_mul_of_nonneg_left ha' hh]
  let T := 8*h*p/33 - 89*h/14520 + 53*p/110 + 943/12100
  have h2 : T ≤ 0.078+0.55*p := by
    unfold T
    linarith only [hp,hh,mul_le_mul_of_nonneg_left hp' hh,mul_le_mul_of_nonneg_right hh' hp]
  have h3 : 0 ≤ -400*h^2/121 + 1070*h/363 + 40*p/11 + 204/121 := by
    nlinarith
  refine h1.trans (le_trans ?_ h2)
  unfold E T
  linarith only [mul_nonneg (sq_nonneg (h-0.15)) h3]

theorem hessian_bound (h1 : a^2+h^2 ≤ 0.11) : a^2+2*h*a < 0.178 := by
  linarith only [h1, sq_nonneg (a-1.618*h),sq_nonneg a,sq_nonneg h]

set_option maxHeartbeats 650000 in
/-- The numerical heart. The last two hypotheses express the extra
perimeter needed to reach U before V on the opposite chain. -/
theorem contradiction (h0 : 0 ≤ h) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (p0 : 0 ≤ p) (px : p ≤ x) (xq : x ≤ q) (xh : x ≤ 1/2)
    (ha : a^2+h^2 ≤ 0.11) (hb : b^2+h^2 ≤ 0.11)
    (hb' : (h+b)^2 ≤ 0.21)
    (below : (1-p)*(1+p-2*x) < a^2+2*h*a)
    (above : x^2-p^2 < (h+b)^2)
    (extra : ∃ y : ℝ, 0 ≤ y ∧ y^2 = p^2+a^2 ∧ y-p ≤ 0.2-20/11*h^2)
    (both : (2*h+a+b)^2 ≤ 0.84-0.4*(q-p)) : False := by
  have hu := hessian_bound ha
  have hp : p < 0.232 := by
    have hp' : p*(1-p) < 0.178 := by
      linarith [mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 1-2*x by linarith)]
    by_contra! hhi
    linarith only [hp',hhi,px,xh,mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ 1/2-p by linarith only [px,xh])]
  have hx : x^2 ≤ 0.21+p^2 := by linarith
  rcases le_or_gt p 0.14 with hsmall|hbig
  · obtain ⟨y,hy,he,he'⟩ := extra
    have he0 : 0 ≤ E h := by
      have hy' : p ≤ y := le_of_sq_le_sq (by linarith only [he,sq_nonneg a]) hy
      unfold E
      linarith
    have hp' : y ≤ E h + p := by unfold E; linarith
    have he2 : a^2 ≤ E h*(E h+2*p) := by linarith [pow_le_pow_left₀ hy hp' 2]
    linarith only [small_line p0 hsmall hx,
      small_tangent p0 hsmall h0 (by nlinarith only [ha, h0, sq_nonneg a]) he0 he2,below]
  have hl := large_line hbig.le hp.le hx
  have hx' : 0.196+p^2 < x^2 := by
    by_contra! hn
    linarith [tighter_line hbig.le hp.le hn]
  have gap : 0.26 < x-p := by
    by_contra! hn
    have hle : x ≤ p+0.26 := by linarith only [hn]
    linarith only [hx',hp,pow_le_pow_left₀ (p0.trans px) hle 2]
  have tall : 0.442 < h+b := by nlinarith only [hx',above,h0,b0]
  have hh : 0.14 < h := by
    by_contra! hn
    have haux : 0.442-h < b := by linarith
    have hs := (sq_lt_sq₀ (by linarith : 0 ≤ 0.442-h) b0).mpr haux
    linarith only [hs,hb,hn,sq_nonneg (h-0.14)]
  have ht : 0.418 < h+a := by nlinarith only [hl,below,hh,a0]
  linarith only [both,xq,gap,pow_le_pow_left₀ (show (0:ℝ) ≤ 0.86 by norm_num)
    (show 0.86 ≤ 2*h+a+b by linarith only [ht,tall]) 2]

end TensorFrontier.Polygon.Thin
