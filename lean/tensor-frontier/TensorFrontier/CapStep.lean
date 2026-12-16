import TensorFrontier.Chain

/-!
# Moving endpoint inequality

The two components of a step are its positive radial increment and
the distance to a test point on the new segment. Squared comparison
puts this pair in a Euclidean disk. No differentiability is used.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {m k : ℕ} {f : X → ℝ}

structure Admissible (m : ℕ) (f : X → ℝ) : Prop where
  lip : ∀ u v : X, f u ≤ f v + m*dist u v
  convex : ∀ {a b : X} (g : Arc a b) {t : ℝ}, t ∈ Set.Icc (0:ℝ) 1 →
    f (g.pt (t*dist a b)) ≤ (1-t)*f a + t*f b

theorem row_admissible (x : Seq X) (m : ℕ) : Admissible m (row x m) :=
  ⟨row_lip x m, fun {_ _} g {_} h => row_convex x m g h⟩

theorem scaled_admissible (p : X) (m : ℕ) : Admissible m (fun x => (m:ℝ)*dist p x) := by
  constructor
  · intro u v
    rw [← mul_add,dist_comm u v]
    exact mul_le_mul_of_nonneg_left (dist_triangle p v u) (by positivity)
  · intro a b g t ht
    linarith only [mul_le_mul_of_nonneg_left (g.convex_dist p ht) (Nat.cast_nonneg (α := ℝ) m)]

def cap (f : X → ℝ) (c y : X) := max (f c) (f y)

private theorem drop_bound (hf : Admissible m f) (hX : CAT0 X) (c u v : X) :
    ∃ w : ℝ, w^2 + (max 0 (dist c v-dist c u))^2 ≤ dist u v^2 ∧
      cap f c u - cap f c v ≤ m*w := by
  rcases le_or_gt (dist c v) (dist c u) with h|h
  · refine ⟨dist u v, by rw [max_eq_left (sub_nonpos.mpr h)]; simp, ?_⟩
    have hc : f c ≤ cap f c v := le_max_left _ _
    have hv : f v ≤ cap f c v := le_max_right _ _
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (show 0 ≤ dist u v from dist_nonneg)]) (by linarith [hf.lip u v])
  have hv : 0 < dist c v := dist_nonneg.trans_lt h
  let t := dist c u / dist c v
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg dist_nonneg hv.le, (div_le_one hv).mpr h.le⟩
  let g := Classical.choice (hX c v)
  let z := g.pt (t*dist c v)
  have hz := g.compare u ht
  rw [dist_comm u c] at hz
  have e : t*dist c v = dist c u := div_mul_cancel₀ _ hv.ne'
  have hh : dist u z^2 ≤ t*(dist u v^2 - (dist c v-dist c u)^2) := by
    refine hz.trans (le_of_eq ?_)
    linear_combination (t*dist c v-dist c u) * e
  refine ⟨dist u z, ?_, ?_⟩
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
    have hn : 0 ≤ dist u v^2 - (dist c v-dist c u)^2 := by
      apply sub_nonneg.mpr
      exact pow_le_pow_left₀ (sub_nonneg.mpr h.le) (by linarith [dist_triangle c u v]) 2
    linarith only [hh, mul_le_of_le_one_left hn ht.2]
  · have hc : f c ≤ cap f c v := le_max_left _ _
    have hv' : f v ≤ cap f c v := le_max_right _ _
    have hj : f z ≤ cap f c v := by
      change f (g.pt (t*dist c v)) ≤ _
      linarith only [hf.convex g ht, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left hv' ht.1]
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (show 0 ≤ dist u z from dist_nonneg)]) (by linarith [hf.lip u z])

/-- Extra credit for every edge strictly between the first and last samples. -/
def bonus (k : ℕ) : ℝ := if k = 0 then 0 else 1/8

private theorem budget (h : k < m) :
    0 ≤ (m:ℝ)^2 - k*(m-k) - bonus k ∧
    (m:ℝ)^2 * (((m:ℝ)-k)^2+(k:ℝ)^2) ≤ ((m:ℝ)^2-k*(m-k)-bonus k)^2 := by
  by_cases hk : k = 0
  · simp [hk,bonus,pow_two,mul_assoc]; positivity
  simp only [bonus, hk, ↓reduceIte]
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have h2 : (k:ℝ)+1 ≤ m := by exact_mod_cast h
  have h3 : (m:ℝ) ≤ 2*k*(m-k) := by
    linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (show (1:ℝ) ≤ m-k by linarith))]
  constructor
  · nlinarith [sq_nonneg ((m:ℝ)-k)]
  · linarith only [pow_le_pow_left₀ (Nat.cast_nonneg m) h3 2,h3,h1,h2]

theorem movement (hf : Admissible m f) (hX : CAT0 X) (c u v : X) (hk : k < m) :
    (m:ℝ)*(m-k)*(dist c v-dist c u) + k*(cap f c u-cap f c v) +
      (k*(m-k)+bonus k)*dist u v ≤ (m:ℝ)^2*dist u v := by
  obtain ⟨w,hw,hd⟩ := drop_bound hf hX c u v
  obtain ⟨hb,hb2⟩ := budget hk
  let r := max 0 (dist c v-dist c u)
  let a := (m:ℝ)-k
  have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hk.le)
  have hcs : (m:ℝ)*(a*r+k*w) ≤ (m^2-k*(m-k)-bonus k)*dist u v := by
    apply le_of_sq_le_sq _ (mul_nonneg hb dist_nonneg)
    have hx : (a*r+k*w)^2 ≤ (a^2+(k:ℝ)^2)*(dist u v)^2 := by
      change w^2+r^2 ≤ _ at hw
      linarith only [sq_nonneg (a*w-(k:ℝ)*r),
        mul_le_mul_of_nonneg_left hw (show 0 ≤ a^2+(k:ℝ)^2 by positivity)]
    rw [mul_pow, mul_pow]
    apply (mul_le_mul_of_nonneg_left hx (sq_nonneg (m:ℝ))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
  have hr : dist c v-dist c u ≤ r := le_max_right _ _
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ (m:ℝ)*a by positivity)
  unfold a at hm hcs
  linarith only [hm,hcs,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) k)]

end TensorFrontier.Polygon
