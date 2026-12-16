import TensorFrontier.Chart
import TensorFrontier.ThinNumbers

/-!
# The obstruction near a diameter

The only metric inputs are the lengths of the two chains, the three
base comparison triangles, and the two-sided comparison bounds. No
monotonicity of projections along a chain is assumed.
-/
noncomputable section
namespace TensorFrontier.Polygon.Thin

private theorem mink {x y a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : x^2+a^2 ≤ c^2) (h2 : y^2+b^2 ≤ d^2) :
    (x+y)^2+(a+b)^2 ≤ (c+d)^2 := by
  have h : x*y+a*b ≤ c*d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [sq_nonneg (x*b-y*a), mul_le_mul h1 h2 (by positivity) (sq_nonneg _)]
  linarith

variable {l r x h u z p a v s q b i j k : ℝ}

private theorem reach (t : Drawing l r x h) :
    1+4*h^2 ≤ (l+r)^2 ∧ 1 ≤ l+r := by
  have hn : 1+4*h^2 ≤ (l+r)^2 := by
    linarith only [mink t.left t.right t.a.ge t.b.ge]
  exact ⟨hn,le_of_sq_le_sq (by nlinarith) (add_nonneg t.left t.right)⟩

private theorem heights (t : Drawing l r x h) (w : Drawing u z p a)
    (hs : l+r+u+z ≤ 2.2) : a^2+h^2 ≤ 0.11 ∧ (h+a)^2 ≤ 0.21 := by
  obtain ⟨e,e'⟩ := reach t
  obtain ⟨f,f'⟩ := reach w
  have e1 : (1:ℝ)^2+(2*h)^2 ≤ (l+r)^2 := by linarith
  have f1 : (1:ℝ)^2+(2*a)^2 ≤ (u+z)^2 := by linarith
  have h1 := mink (by linarith : 0 ≤ l+r) (by linarith : 0 ≤ u+z) e1 f1
  have h2 : (l+r+(u+z))^2 ≤ 2.2^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 := mul_nonneg (sub_nonneg.mpr e') (sub_nonneg.mpr f')
  have h4 := mul_nonneg (show 0 ≤ l+r+u+z-0.2 by linarith) (sub_nonneg.mpr hs)
  constructor <;> linarith

private theorem width (t : Drawing l r x h) (w : Drawing u z p a)
    (w' : Drawing v s q b) (hs : l+r+u+k+s ≤ 2.2) (hk : q-p ≤ k) :
    (2*h+a+b)^2 ≤ 0.84-0.4*(q-p) := by
  have e := reach t
  have e1 : (1:ℝ)^2+(2*h)^2 ≤ (l+r)^2 := by linarith [e.1]
  have e2 := mink w.left w'.right w.a.ge w'.b.ge
  have h1 := mink (by linarith [e.2] : 0 ≤ l+r) (add_nonneg w.left w'.right) e1 e2
  have h2 : (l+r+(u+s))^2 ≤ (2.2-(q-p))^2 :=
    pow_le_pow_left₀ (by linarith [e.2,w.left,w'.right]) (by linarith) 2
  linarith only [h1,h2]

private theorem extra (t : Drawing l r x h) (w : Drawing u z p a)
    (w' : Drawing v s q b) (hs : l+r+u+k+s ≤ 2.2) (hk : q-p ≤ k) :
    u-p ≤ 0.2-20/11*h^2 := by
  have hh : 1-q ≤ s := le_of_sq_le_sq (by nlinarith [w'.b]) w'.right
  have hp : p ≤ u := le_of_sq_le_sq (by nlinarith [w.a]) w.left
  have ht := reach t
  have he : l+r ≤ 1.2 := by linarith
  have hg : 4*h^2 ≤ 2.2*(l+r-1) := by
    linarith only [ht.1,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ht.2)]
  linarith

private theorem half (t : Drawing l r x h) (w : Drawing u z p a)
    (w' : Drawing v s q b) (hs : l+r+u+k+s ≤ 2.2) (hk : q-p ≤ k)
    (hu : z ≤ k+s) (hv : v ≤ u+k) (hp : p ≤ x) (hq : x ≤ q)
    (hi : i^2 ≤ (x-p)^2+(h+a)^2) (hj : j^2 ≤ (x-q)^2+(h+b)^2)
    (hf : min r z < i) (hg : min l v < j) (hij : k < min i j) (hx : x ≤ 1/2) : False := by
  obtain ⟨a1,a2⟩ := heights t w (by linarith)
  obtain ⟨b1,b2⟩ := heights t w' (by linarith)
  have hr : r < i := by
    rcases min_lt_iff.mp hf with hr|hz
    · exact hr
    have hz2 := (sq_lt_sq₀ w.right (w.right.trans hz.le)).mpr hz
    have h1 : 1/4 ≤ (1-p)^2-(x-p)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (sub_nonneg.mpr hp)]
    linarith only [hi,w.b,hz2,h1,a2,sq_nonneg a]
  have below : (1-p)*(1+p-2*x) < a^2+2*h*a := by
    linarith only [t.b,hi,(sq_lt_sq₀ t.right (t.right.trans hr.le)).mpr hr]
  have hxj : x < j := by
    have h1 : x ≤ l := le_of_sq_le_sq (by nlinarith [t.a]) t.left
    have h2 : q ≤ v := le_of_sq_le_sq (by nlinarith [w'.a]) w'.left
    exact (le_min h1 (hq.trans h2)).trans_lt hg
  have above : x^2-p^2 < (h+b)^2 := by
    rcases le_total (q-x) p with h0|h0
    · linarith only [hj,pow_le_pow_left₀ (sub_nonneg.mpr hq) h0 2,
        (sq_lt_sq₀ t.lo (t.lo.trans hxj.le)).mpr hxj]
    · have h1 := hk.trans_lt (lt_min_iff.mp hij).2
      have h2 := (sq_lt_sq₀ (sub_nonneg.mpr (hp.trans hq))
        (t.lo.trans hxj.le)).mpr h1
      linarith only [hj,h2,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h0)]
  exact contradiction t.high w.high w'.high w.lo hp hq hx a1 b1 b2 below above
    ⟨u,w.left,w.a,extra t w w' hs hk⟩ (width t w w' hs hk)

theorem impossible (t : Drawing l r x h) (w : Drawing u z p a)
    (w' : Drawing v s q b) (hs : l+r+u+k+s ≤ 2.2) (hk : q-p ≤ k)
    (hu : z ≤ k+s) (hv : v ≤ u+k) (hp : p ≤ x) (hq : x ≤ q)
    (hi : i^2 ≤ (x-p)^2+(h+a)^2) (hj : j^2 ≤ (x-q)^2+(h+b)^2)
    (hf : min r z < i) (hg : min l v < j) (hij : k < min i j) : False := by
  rcases le_total x (1/2) with hx|hx
  · exact half t w w' hs hk hu hv hp hq hi hj hf hg hij hx
  · apply half (i := j) (j := i) (k := k) t.flip w'.flip w.flip <;>
      first | assumption | rw [min_comm]; exact hij | linarith

end TensorFrontier.Polygon.Thin
