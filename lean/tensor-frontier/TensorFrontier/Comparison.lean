import TensorFrontier.CAT
import Mathlib.Tactic.LinearCombination

/-!
# Metric consequences of CAT(0) comparison
-/
noncomputable section
namespace TensorFrontier
variable {X : Type*} [MetricSpace X] {a b : X} {t : ℝ}

namespace Arc

theorem frac_mem (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t*dist a b ∈ Set.Icc 0 (dist a b) :=
  ⟨mul_nonneg ht.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg ht.2⟩

theorem radial (g : Arc a b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist a (g.pt (t*dist a b)) = t*dist a b ∧
    dist b (g.pt (t*dist a b)) = (1-t)*dist a b := by
  have e := g.iso 0 zero_mem _ (frac_mem ht)
  have f := g.iso _ end_mem _ (frac_mem ht)
  rw [g.start,zero_sub,abs_neg,abs_of_nonneg (frac_mem ht).1] at e
  rw [g.finish,abs_of_nonneg (sub_nonneg.mpr (frac_mem ht).2)] at f
  exact ⟨e, by linarith⟩

theorem convex_dist (g : Arc a b) (x : X) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist x (g.pt (t*dist a b)) ≤ (1-t)*dist x a + t*dist x b := by
  have h0 := sub_nonneg.mpr ht.2
  apply le_of_sq_le_sq _
    (add_nonneg (mul_nonneg h0 dist_nonneg) (mul_nonneg ht.1 dist_nonneg))
  have hh : |dist x a - dist x b| ≤ dist a b := by
    rw [abs_le]
    constructor <;> linarith [dist_triangle x a b, dist_triangle x b a, dist_comm a b]
  have hx := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hx
  linarith only [g.compare x ht, mul_le_mul_of_nonneg_left hx (mul_nonneg ht.1 h0)]

end Arc

namespace CAT0

/-- Squared quadrilateral comparison with two independent barycentric
parameters, obtained by applying CN twice. -/
theorem quad (h : CAT0 X) (a b c d : X) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    s*(1-s)*dist a c^2 + t*(1-t)*dist b d^2 ≤
      (1-s)*(1-t)*dist a b^2 + s*(1-t)*dist c b^2 +
      (1-s)*t*dist a d^2 + s*t*dist c d^2 := by
  let g := Classical.choice (h a c)
  let k := Classical.choice (h b d)
  have u := g.compare b hs
  have v := g.compare d hs
  have w := k.compare (g.pt (s*dist a c)) ht
  rw [dist_comm b a, dist_comm b c,dist_comm b (g.pt _)] at u
  rw [dist_comm d a, dist_comm d c,dist_comm d (g.pt _)] at v
  linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left v ht.1, w,
    sq_nonneg (dist (g.pt (s*dist a c)) (k.pt (t*dist b d)))]

/-- Ptolemy in CAT(0). Choose the two barycentric parameters so the
opposite weighted side squares agree pairwise. -/
theorem ptolemy (h : CAT0 X) (a b c d : X) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist c b := by
  by_cases ab : a = b
  · subst b
    simp [dist_comm c a, mul_comm]
  by_cases bc : c = b
  · subst b
    simp
  by_cases cd : c = d
  · subst d
    simp [dist_comm c b]
  by_cases ad : a = d
  · subst d
    simp [dist_comm c a,dist_comm b a,mul_comm]
  let x := dist a b
  let y := dist c b
  let z := dist c d
  let w := dist a d
  have hx : 0 < x := dist_pos.mpr ab
  have hy : 0 < y := dist_pos.mpr bc
  have hz : 0 < z := dist_pos.mpr cd
  have hw : 0 < w := dist_pos.mpr ad
  let S := x*w+y*z
  let T := x*y+w*z
  have hS : 0 < S := by unfold S; positivity
  have hT : 0 < T := by unfold T; positivity
  let s := x*w/S
  let t := x*y/T
  have hs : s ∈ Set.Icc (0:ℝ) 1 := by
    unfold s
    exact ⟨by positivity,(div_le_one hS).mpr (le_add_of_nonneg_right (by positivity))⟩
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    unfold t
    exact ⟨by positivity,(div_le_one hT).mpr (le_add_of_nonneg_right (by positivity))⟩
  have H := h.quad a b c d hs ht
  change s*(1-s)*dist a c^2 + t*(1-t)*dist b d^2 ≤
    (1-s)*(1-t)*x^2 + s*(1-t)*y^2 + (1-s)*t*w^2 + s*t*z^2 at H
  have es : 1-s = y*z/S := by unfold s; field_simp; unfold S; ring
  have et : 1-t = w*z/T := by unfold t; field_simp; unfold T; ring
  rw [es,et] at H
  unfold s t at H
  field_simp at H
  change dist a c * dist b d ≤ x*z + w*y
  have ht' : 0 < 2*S*T := by positivity
  apply le_of_mul_le_mul_left _ ht'
  linarith only [H, sq_nonneg (T*dist a c-S*dist b d)]

end CAT0
end TensorFrontier
