import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A tube estimate around a long spectral wire

The data in `Ray` are derived in SidePrice and FootTest by passing
to an infinitesimal configuration at a metric projection. Comparison
and Pythagoras at finite scales supply the hinge inequality and the
sign. The side inequality follows by comparison with a flat triangle.
The construction uses no external geometric hypotheses beyond the
ones checked in those modules. The mass test here needs only three
points and a particular choice of nonnegative weights.
-/
noncomputable section
open Real

namespace TensorFrontier.Wire

/-- Local data on one side of the foot. The distances from the foot to the
two endpoints are a, b. The distance to the first endpoint is p. -/
structure Ray (a b R p : ℝ) where
  u : ℝ
  nonneg : 0 ≤ u
  le_R : u ≤ R
  hinge : a^2 + R^2 + 2*a*u ≤ p^2
  side : a + b + √(a^2 + R^2 + 2*a*u) + √(b^2 + R^2 - 2*b*u) ≤ 2

/-- Zhou's mass inequality on any three (possibly coincident) sites.
The weights are unrestricted up to nonnegativity. -/
def Mass (D p q : ℝ) : Prop :=
  ∀ A B C : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ C →
    4*(A*B*D + A*C*p + B*C*q) ≤ (A+B+C)^2

/-- Geometric inputs at a single site relative to a pair at diameter D.
The distance function is read on the closed interval [0,D]. -/
structure Site (D : ℝ) where
  s : ℝ
  r : ℝ → ℝ
  left : 0 ≤ s
  right : s ≤ D
  nonneg : ∀ t, 0 ≤ t → t ≤ D → 0 ≤ r t
  diamL : r 0 ≤ D
  diamR : r D ≤ D
  projL : s^2 + (r s)^2 ≤ (r 0)^2
  projR : (D-s)^2 + (r s)^2 ≤ (r D)^2
  triangle : ∀ t, 0 ≤ t → t ≤ D → r t ≤ r s + |t-s|
  cn : ∀ t, 0 ≤ t → t ≤ D →
    D*(r t)^2 ≤ (D-t)*(r 0)^2 + t*(r D)^2 - D*t*(D-t)
  mass : Mass D (r 0) (r D)
  rays : 0 < s → s < D → 0 < r s →
    Nonempty (Ray s (D-s) (r s) (r 0)) ∧ Nonempty (Ray (D-s) s (r s) (r D))

variable {D p q a b R : ℝ}

theorem Mass.unit (h : Mass D p q) : D ≤ 1 := by
  linarith [h 1 1 0 (by norm_num) (by norm_num) le_rfl]

theorem Mass.flip (h : Mass D p q) : Mass D q p := by
  intro A B C hA hB hC
  linarith [h B A C hB hA hC]

theorem Mass.sum (h : Mass D p q) : p + q ≤ 1 + √(1-D) := by
  by_cases hp : 0 ≤ p + q - 1
  · have hm := h 1 1 (2*(p+q-1)) (by norm_num) (by norm_num) (by positivity)
    have hx : (p + q - 1)^2 ≤ 1-D := by linarith
    linarith [(Real.le_sqrt hp (sub_nonneg.mpr h.unit)).mpr hx]
  · linarith [Real.sqrt_nonneg (1-D)]

/-- Fixed test masses suffice near the left end. -/
theorem Mass.tilt (h : Mass D p q) : 7*p + 8*q ≤ 8*D + 64*(1-D) := by
  linarith [h (7/8) 1 (1/8) (by norm_num) (by norm_num) (by norm_num)]

/-- Reflection in the base, in scalar form. -/
private theorem reflect_bound {x y z : ℝ} (hz : 0 ≤ z) :
    (x+y)^2 + 4*z ≤ (√(x^2+z) + √(y^2+z))^2 := by
  have hx := Real.sq_sqrt (show 0 ≤ x^2+z by positivity)
  have hy := Real.sq_sqrt (show 0 ≤ y^2+z by positivity)
  have h : x*y+z ≤ √(x^2+z) * √(y^2+z) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hx, hy]
    nlinarith [mul_nonneg hz (sq_nonneg (x-y))]
  nlinarith

theorem Ray.axial (l : Ray a b R p) (hp : 0 ≤ p) : a + l.u ≤ p := by
  apply le_of_sq_le_sq _ hp
  nlinarith [l.hinge, l.le_R, l.nonneg]

theorem Ray.transverse (l : Ray a b R p) :
    R^2 - l.u^2 ≤ 1 - (a+b) := by
  have hz : 0 ≤ R^2-l.u^2 := by nlinarith [l.nonneg, l.le_R]
  have hr := reflect_bound (x := a+l.u) (y := b-l.u) hz
  rw [show (a+l.u)^2+(R^2-l.u^2) = a^2+R^2+2*a*l.u by ring,
      show (b-l.u)^2+(R^2-l.u^2) = b^2+R^2-2*b*l.u by ring] at hr
  have h := l.side
  have hs : √(a^2+R^2+2*a*l.u) + √(b^2+R^2-2*b*l.u) ≤ 2-(a+b) := by linarith
  have hh := pow_le_pow_left₀ (by positivity) hs 2
  linarith

namespace Site
variable (x : Site D)
include x in
theorem D_nonneg : 0 ≤ D := x.left.trans x.right
theorem p_nonneg : 0 ≤ x.r 0 := x.nonneg 0 le_rfl x.D_nonneg
theorem q_nonneg : 0 ≤ x.r D := x.nonneg D x.D_nonneg le_rfl
theorem R_nonneg : 0 ≤ x.r x.s := x.nonneg _ x.left x.right

theorem tube_sq : (x.r x.s)^2 ≤ 1-D + (√(1-D)+(1-D))^2/4 := by
  have he := sub_nonneg.mpr x.mass.unit
  rcases eq_or_lt_of_le x.R_nonneg with h|h
  · rw [← h, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hs : 0 < x.s := by
    by_contra! hn
    nlinarith [x.projR, x.diamR, x.q_nonneg, x.left, x.D_nonneg]
  have ht : x.s < D := by
    by_contra! hn
    nlinarith [x.projL, x.diamL, x.p_nonneg, x.left, x.D_nonneg]
  obtain ⟨⟨l⟩,⟨r⟩⟩ := x.rays hs ht h
  have ha := l.axial x.p_nonneg
  have hb := r.axial x.q_nonneg
  have hc := x.mass.sum
  rcases le_total l.u r.u with hh|hh
  · have hu : 2*l.u ≤ √(1-D)+(1-D) := by linarith
    linarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) l.nonneg) hu 2,
      l.transverse]
  · have hu : 2*r.u ≤ √(1-D)+(1-D) := by linarith
    linarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) r.nonneg) hu 2,
      r.transverse]

theorem tube : x.r x.s ≤ √(5*(1-D)/4) + (1-D)/2 := by
  have he := sub_nonneg.mpr x.mass.unit
  have hr : √(1-D) ≤ √(5*(1-D)/4) := Real.sqrt_le_sqrt (by linarith)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [x.tube_sq, Real.sq_sqrt he,
    Real.sq_sqrt (show 0 ≤ 5*(1-D)/4 by positivity), mul_le_mul_of_nonneg_right hr he]


private theorem near_end {s h z c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ s) (hs' : s ≤ h)
    (hR : 0 ≤ R) (ht : z ≤ R+(h-s)) (hl : s^2+R^2 ≤ p^2)
    (hr : (D-s)^2 + R^2 ≤ q^2) (hm : Mass D p q)
    (hc : 0 < c) (hh : 2048*(1-D) ≤ c*h)
    (hz : z^2 ≤ h^2 + p^2) :
    z ≤ h + c*(1-D) := by
  have he := sub_nonneg.mpr hm.unit
  have ht' : 0 ≤ h := hs.trans hs'
  rcases le_or_gt z h with hzh|hzh
  · exact hzh.trans (le_add_of_nonneg_right (by positivity))
  have hR' : s < R := by linarith
  have hsp : 4*s ≤ 3*p := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg s]
  have hq' : D-s ≤ q := by
    apply le_of_sq_le_sq _ hq
    linarith [sq_nonneg R]
  have hp' : p ≤ 64*(1-D) := by linarith [hm.tilt]
  apply le_of_sq_le_sq _ (by positivity)
  linarith [pow_le_pow_left₀ hp hp' 2, mul_le_mul_of_nonneg_right hh he,
    sq_nonneg (c*(1-D))]

theorem near_left {h c : ℝ} (hs : x.s ≤ h) (hd : h ≤ D) (hd0 : 0 < D)
    (hc : 0 < c) (hh : 2048*(1-D) ≤ c*h) : x.r h ≤ h + c*(1-D) := by
  have ht := x.triangle h (x.left.trans hs) hd
  rw [abs_of_nonneg (sub_nonneg.mpr hs)] at ht
  apply near_end x.p_nonneg x.q_nonneg x.left hs x.R_nonneg ht
    x.projL x.projR x.mass hc hh
  apply le_of_mul_le_mul_left _ hd0
  linarith [x.cn h (x.left.trans hs) hd,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x.q_nonneg x.diamR 2) (x.left.trans hs),
    mul_nonneg (x.left.trans hs) (sq_nonneg (x.r 0))]

theorem near_right {h c : ℝ} (hs : h ≤ x.s) (hd : 0 ≤ h) (hd0 : 0 < D)
    (hc : 0 < c) (hh : 2048*(1-D) ≤ c*(D-h)) : x.r h ≤ (D-h) + c*(1-D) := by
  have ht := x.triangle h hd (hs.trans x.right)
  rw [abs_of_nonpos (sub_nonpos.mpr hs)] at ht
  have ht' : x.r h ≤ x.r x.s + ((D-h)-(D-x.s)) := by linarith
  have hr : (D-(D-x.s))^2 + x.r x.s ^ 2 ≤ x.r 0 ^ 2 := by
    rw [sub_sub_cancel]
    exact x.projL
  apply near_end x.q_nonneg x.p_nonneg (sub_nonneg.mpr x.right)
    (sub_le_sub_left hs D) x.R_nonneg ht' x.projR hr x.mass.flip hc hh
  apply le_of_mul_le_mul_left _ hd0
  have h' := sub_nonneg.mpr (hs.trans x.right)
  linarith [x.cn h hd (hs.trans x.right),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x.p_nonneg x.diamL 2) h',
    mul_nonneg h' (sq_nonneg (x.r D))]

/-- A convenient coarse form for sites close to an endpoint. -/
theorem coarse (hd : 1-D ≤ 1/128) : x.r x.s ≤ 1/8 := by
  have h : √(5*(1-D)/4) ≤ 15/128 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  linarith [x.tube]


end Site
end TensorFrontier.Wire
