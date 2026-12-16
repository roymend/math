import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# A three-point variance certificate

Contact positions are unnecessary. For a balanced triple of forces,
test against sides of a second triangle built about a weighted center
of the force triangle. Barycentric weights will be half the mass
opposite each vertex's side, subtracted from one half.
-/
noncomputable section
open Finset
open scoped BigOperators RealInnerProductSpace
namespace TensorFrontier.Robust

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b c p q r L : ℝ}

def variance (a b c : ℝ) (x y : E) :=
  a*b*‖x-y‖^2 + a*c*‖x‖^2 + b*c*‖y‖^2

def bary (a b : ℝ) (x y : E) := a • x + b • y

theorem spread (x y : E) (sum : a+b+c=1) :
    a*‖x-bary a b x y‖^2 + b*‖y-bary a b x y‖^2 + c*‖bary a b x y‖^2 =
    variance a b c x y := by
  have ec : c = 1-a-b := by linarith
  subst c
  simp only [bary,variance,norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm y x,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem dual (x y : E) (sum : a+b+c=1) :
    ⟪x,a • (x-bary a b x y)⟫ + ⟪y,b • (y-bary a b x y)⟫ = variance a b c x y := by
  have ec : c = 1-a-b := by linarith
  subst c
  simp only [bary,variance,norm_sub_sq_real,real_inner_smul_right,inner_sub_right,
    inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm y x]
  ring

theorem scalar_cs (x y z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (sum : a+b+c=1) :
    (a*x+b*y+c*z)^2 ≤ a*x^2 + b*y^2 + c*z^2 := by
  have eq : (a+b+c)*(a*x^2+b*y^2+c*z^2)-(a*x+b*y+c*z)^2 =
      a*b*(x-y)^2 + a*c*(x-z)^2 + b*c*(y-z)^2 := by ring
  rw [sum,one_mul] at eq
  exact sub_nonneg.mp (by rw [eq];positivity)

theorem sides (x y : E) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (sum : a+b+c=1) :
    ‖a • (x-bary a b x y)‖ + ‖b • (y-bary a b x y)‖ +
      ‖a • (x-bary a b x y) + b • (y-bary a b x y)‖ ≤ Real.sqrt (variance a b c x y) := by
  have e : a • (x-bary a b x y) + b • (y-bary a b x y) = c • bary a b x y := by
    have ec : c = 1-a-b := by linarith
    rw [ec,bary]
    module
  rw [e,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]
  exact Real.le_sqrt_of_sq_le ((scalar_cs _ _ _ ha hb hc sum).trans_eq (spread x y sum))

theorem products (hp : p ≤ 1/2) (hq : q ≤ 1/2) (hr : r ≤ 1/2) (sum : p+q+r=1) :
    1/4 ≤ (1-p)*(1-q)*(1-r) := by
  have h (u : ℝ) (e : u ≤ 1/2) : 0 ≤ 1-2*u := by linarith
  have a := h p hp
  have b := h q hq
  have c := h r hr
  linarith only [sum,mul_nonneg a b,mul_nonneg a c,mul_nonneg b c,mul_nonneg (mul_nonneg a b) c]

omit [InnerProductSpace ℝ E] in
theorem variance_lower (x y : E)
    (hp : p ≤ 1/2) (hq : q ≤ 1/2) (hr : r ≤ 1/2) (sum : p+q+r=1)
    (dx : L^2*r*(1-r) ≤ ‖x‖^2) (dy : L^2*q*(1-q) ≤ ‖y‖^2)
    (dxy : L^2*p*(1-p) ≤ ‖x-y‖^2) :
    L^2/16 ≤ variance ((1-q)/2) ((1-r)/2) ((1-p)/2) x y := by
  let a := (1-q)/2
  let b := (1-r)/2
  let c := (1-p)/2
  have ha : 0 ≤ a := by unfold a;linarith
  have hb : 0 ≤ b := by unfold b;linarith
  have hc : 0 ≤ c := by unfold c;linarith
  calc
    _ ≤ L^2/4*((1-p)*(1-q)*(1-r)) := by
      nlinarith [mul_le_mul_of_nonneg_left (products hp hq hr sum) (sq_nonneg L)]
    _ = a*b*(L^2*p*(1-p)) + a*c*(L^2*r*(1-r)) + b*c*(L^2*q*(1-q)) := by
      unfold a b c
      linear_combination -L^2/4*(1-p)*(1-q)*(1-r)*sum
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left dxy (mul_nonneg ha hb))
      (mul_le_mul_of_nonneg_left dx (mul_nonneg ha hc))) (mul_le_mul_of_nonneg_left dy (mul_nonneg hb hc))


end TensorFrontier.Robust
