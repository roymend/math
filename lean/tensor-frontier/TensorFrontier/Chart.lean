import TensorFrontier.Projection
import Mathlib.Analysis.Real.Sqrt

/-!
# Coordinates relative to a diameter

Draw the Euclidean comparison triangle on the unit interval, separately
for each site. We control distances by the difference of the abscissae
from below and by drawing the triangles on opposite sides from above.
The latter estimate uses a test point on the base segment.
-/
noncomputable section
open Real
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {u v : X}

structure Drawing (l r x h : ℝ) : Prop where
  left : 0 ≤ l
  right : 0 ≤ r
  lo : 0 ≤ x
  hi : x ≤ 1
  high : 0 ≤ h
  a : l^2 = x^2+h^2
  b : r^2 = (1-x)^2+h^2

theorem Drawing.flip {l r x h : ℝ} (q : Drawing l r x h) :
    Drawing r l (1-x) h :=
  ⟨q.right,q.left,sub_nonneg.mpr q.hi,by linarith [q.lo],q.high,q.b,by simpa using q.a⟩

structure Chart (X : Type*) [MetricSpace X] where
  A : X
  B : X
  pos : 0 < dist A B

namespace Chart
variable (g : Chart X)

def d (u v : X) := dist u v / dist g.A g.B
def x (u : X) := (1 + g.d g.A u ^ 2 - g.d g.B u ^ 2)/2
def y (u : X) := √((g.d g.A u)^2 - (g.x u)^2)

theorem nonneg (u v : X) : 0 ≤ g.d u v := div_nonneg dist_nonneg g.pos.le
theorem comm (u v : X) : g.d u v = g.d v u := by unfold d; rw [dist_comm]
theorem tri (u r v : X) : g.d u v ≤ g.d u r + g.d r v := by
  unfold d
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) g.pos.le

@[simp] theorem self (u : X) : g.d u u = 0 := by simp [d]
@[simp] theorem unit : g.d g.A g.B = 1 := div_self g.pos.ne'
@[simp] theorem xA : g.x g.A = 0 := by simp [x,g.comm g.B g.A]
@[simp] theorem xB : g.x g.B = 1 := by norm_num [x]

theorem draw (ha : dist g.A u ≤ dist g.A g.B) (hb : dist g.B u ≤ dist g.A g.B) :
    Drawing (g.d g.A u) (g.d g.B u) (g.x u) (g.y u) := by
  have ua : g.d g.A u ≤ 1 := (div_le_one g.pos).mpr ha
  have ub : g.d g.B u ≤ 1 := (div_le_one g.pos).mpr hb
  have la := g.nonneg g.A u
  have lb := g.nonneg g.B u
  have hs := g.tri g.A u g.B
  rw [g.unit,g.comm u g.B] at hs
  have h1 : 0 ≤ g.x u := by unfold x; nlinarith
  have h2 : g.x u ≤ 1 := by unfold x; nlinarith
  have h3 : g.x u ≤ g.d g.A u := by
    unfold x
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr ua) (show 1-g.d g.A u ≤ g.d g.B u by linarith) 2]
  have hy : (g.y u)^2 = g.d g.A u^2 - g.x u^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ h1 h3 2))
  refine ⟨la,lb,h1,h2,Real.sqrt_nonneg _,by linarith,?_⟩
  have hx : 2*g.x u = 1 + g.d g.A u ^ 2 - g.d g.B u ^ 2 := by unfold x; ring
  linarith

theorem lower (hX : CAT0 X) (u v : X) : g.x v - g.x u ≤ g.d u v := by
  have hp := g.pos
  unfold x d
  field_simp
  linarith only [hX.cauchy g.A g.B u v g.pos]

private theorem draw_test (γ : Arc g.A g.B)
    (h : Drawing (g.d g.A u) (g.d g.B u) (g.x u) (g.y u))
    {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    (g.d u (γ.pt (w*dist g.A g.B)))^2 ≤ (g.x u-w)^2+(g.y u)^2 := by
  have hn : (g.d u (γ.pt (w*dist g.A g.B)))^2 ≤
      (1-w)*(g.d g.A u)^2+w*(g.d g.B u)^2-w*(1-w) := by
    have hp := g.pos
    have e := γ.compare u hw
    rw [dist_comm u g.A,dist_comm u g.B] at e
    unfold d
    field_simp
    linarith only [e]
  rw [h.a,h.b] at hn
  linarith only [hn]

private theorem propagate {a b l r w z : ℝ} (hl : 0 ≤ l) (_hs : 0 < l+r)
    (hb : z^2 ≤ (a-w)^2+l^2) (hw : w*(l+r) = a*r+b*l) :
    (l+r)*z ≤ l*√((a-b)^2+(l+r)^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg (l+r))).trans (le_of_eq ?_)
  have he : (l+r)*(a-w) = l*(a-b) := by linarith
  linear_combination ((l+r)*(a-w)+l*(a-b))*he

theorem upper (hX : CAT0 X)
    (hu : Drawing (g.d g.A u) (g.d g.B u) (g.x u) (g.y u))
    (hv : Drawing (g.d g.A v) (g.d g.B v) (g.x v) (g.y v)) :
    g.d u v^2 ≤ (g.x u-g.x v)^2+(g.y u+g.y v)^2 := by
  let γ := Classical.choice (hX g.A g.B)
  have h1 := hu.high
  have h2 := hv.high
  rcases eq_or_lt_of_le (add_nonneg h1 h2) with h|h
  · let z := γ.pt (g.x u*dist g.A g.B)
    have e1 : g.d u z ^ 2 ≤ (g.x u-g.x u)^2+(g.y u)^2 :=
      g.draw_test γ hu ⟨hu.lo,hu.hi⟩
    have e2 : g.d v z ^ 2 ≤ (g.x v-g.x u)^2+(g.y v)^2 :=
      g.draw_test γ hv ⟨hu.lo,hu.hi⟩
    have hu0 : g.y u = 0 := by linarith
    have hd : g.d u v ≤ g.d v z := by
      have htri := g.tri u z v
      rw [g.comm z v] at htri
      rw [hu0] at e1
      nlinarith
    linarith only [pow_le_pow_left₀ (g.nonneg u v) hd 2,e2,
      congrArg (fun a => (a+g.y v)^2) hu0]
  let w := (g.x u*g.y v+g.x v*g.y u)/(g.y u+g.y v)
  have hw : w ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (mul_nonneg hu.lo h2) (mul_nonneg hv.lo h1)) h.le,
      (div_le_one h).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_right hu.hi h2, mul_le_mul_of_nonneg_right hv.hi h1]
  have e : w*(g.y u+g.y v) = g.x u*g.y v+g.x v*g.y u := div_mul_cancel₀ _ h.ne'
  have e' : w*(g.y v+g.y u) = g.x v*g.y u+g.x u*g.y v := by linarith
  have hl := propagate h1 h (g.draw_test γ hu hw) e
  have hr := propagate h2 (by linarith : 0 < g.y v+g.y u) (g.draw_test γ hv hw) e'
  rw [show (g.x v-g.x u)^2=(g.x u-g.x v)^2 by ring,add_comm (g.y v) (g.y u)] at hr
  have ht := g.tri u (γ.pt (w*dist g.A g.B)) v
  rw [g.comm (γ.pt _) v] at ht
  rw [← Real.le_sqrt (g.nonneg _ _) (by positivity)]
  apply le_of_mul_le_mul_left _ h
  linarith only [hl,hr,mul_le_mul_of_nonneg_left ht h.le]

end Chart
end TensorFrontier.Polygon
