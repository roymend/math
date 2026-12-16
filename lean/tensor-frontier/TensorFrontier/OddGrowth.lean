import TensorFrontier.SpectralSites
import TensorFrontier.Rank

/-!
# The growth question in Zhou's Problem 8.3

The analytic estimates that give the upper constant 5/16 and
convert the triangular lower bound to the constant 1/8.
-/
noncomputable section
open Real Finset
namespace TensorFrontier.Wire

variable {m : ℕ} {D H c L ε : ℝ}

private theorem defect {u : ℝ} (hu : 0 < u)
    (h : 4*u^2 ≤ D*(2*u+1)^2) : u*(1-D) ≤ 1 := by
  apply le_of_mul_le_mul_left _ (show 0 < (2*u+1)^2 by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_left h hu.le]

private theorem complete_square {A e z : ℝ} (ha : 0 ≤ A) (he : 0 ≤ e)
    (hz : z + A*e ≤ √(5*e/4)) : A*z ≤ 5/16 := by
  have hh := sq_nonneg (2*A*√(5*e/4)-5/4)
  have hs := Real.sq_sqrt (show 0 ≤ 5*e/4 by positivity)
  linarith only [hh,congrArg (fun x => A^2*x) hs,mul_le_mul_of_nonneg_left hz ha]

/-- Free continuous parameters make the estimates independent of
integer rounding. -/
structure Budget (m c L ε : ℝ) : Prop where
  small : c ≤ 1/8
  pos : 0 < c
  eps : 4*c ≤ ε
  scale : c*L = 2048
  scale_pos : 0 < L
  large : 128 ≤ m
  long : 8*L ≤ m
  absorb : L + 1 ≤ m*c

theorem choose_budget (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ c L, Budget m c L ε := by
  let c := min (1/8:ℝ) (ε/4)
  have hc : 0 < c := by unfold c; positivity
  let L := 2048/c
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (max 128 (max (8*L) ((L+1)/c)))
  refine ⟨M,fun m hm => ⟨c,L,?_⟩⟩
  have hh : max 128 (max (8*L) ((L+1)/c)) ≤ (m:ℝ) := hM.le.trans (by exact_mod_cast hm)
  rw [max_le_iff, max_le_iff] at hh
  refine ⟨min_le_left _ _,hc,?_,?_,hl,hh.1,hh.2.1,(div_le_iff₀ hc).mp hh.2.2⟩
  · linarith [show c ≤ ε/4 from min_le_right _ _]
  · exact mul_div_cancel₀ _ hc.ne'

private theorem final_estimate {u : ℝ} (b : Budget u c L ε) (hd : D ≤ 1)
    (h : H ≤ u*D+2*u*c*(1-D)+√(5*(1-D)/4)+(1-D)/2+L*(1-D)) :
    u*(H-u) ≤ 5/16+ε := by
  have hc := b.small
  have hc0 := b.pos
  have he : 0 ≤ 1-D := sub_nonneg.mpr hd
  have h1 : 0 < 1-3*c := by linarith
  have hu : 0 < u := by linarith [b.large]
  have h2 : H-u + (u*(1-3*c))*(1-D) ≤ √(5*(1-D)/4) := by
    linarith only [h,he,mul_le_mul_of_nonneg_right b.absorb he]
  have h3 := complete_square (mul_pos hu h1).le he h2
  apply le_of_mul_le_mul_left _ h1
  linarith only [h3,mul_le_mul_of_nonneg_left b.eps h1.le,
    mul_le_mul_of_nonneg_left hc hc0.le, hc0]

/-- Geometric form. The proof needs neither a field nor a spectral
functional once the displayed local tests are in hand. -/
theorem geometric_upper {X : Type*} [MetricSpace X] {p : Fin (m+(m+1)) → X}
    (b : Budget m c L ε) (hX : CAT0 X) (h : Tests p) (price : Star p H) :
    (m:ℝ)*(H-m) ≤ 5/16+ε := by
  have hm : 0 < (m:ℝ) := by linarith [b.large]
  have hε : 0 < ε := by linarith [b.eps,b.pos]
  rcases le_or_gt H (m:ℝ) with hH|hH
  · exact (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hH)).trans (by positivity)
  obtain ⟨i,j,hD,hd⟩ := h.diameter (by omega)
  let D := dist (p i) (p j)
  have h0 : 4*H^2 ≤ D*(2*m+1:ℝ)^2 := by
    have h1 := h.initial_bound hX (by omega) (hm.trans hH).le price dist_nonneg hd
    push_cast at h1
    unfold D
    linarith only [h1]
  have d := defect (D := D) hm (by linarith [pow_le_pow_left₀ hm.le hH.le 2])
  have e : 0 ≤ 1-D := sub_nonneg.mpr hD
  have small : 1-D ≤ 1/128 := by
    linarith only [d,mul_le_mul_of_nonneg_right b.large e]
  have hw : L*(1-D) ≤ 1/8 := by
    linarith only [d,mul_le_mul_of_nonneg_right b.long e]
  let g := Classical.choice (hX (p i) (p j))
  obtain ⟨x,hx⟩ := h.project g (by change 0 < D; linarith) hd
  have hscale : 2048*(1-D) ≤ c*(L*(1-D)) := by rw [← mul_assoc,b.scale]
  obtain ⟨z,_,_,hz⟩ := median_bound x small (mul_nonneg b.scale_pos.le e) hw b.pos hscale
  simp_rw [hx] at hz
  exact final_estimate b hD ((price (g.pt z)).trans hz)

/-- Zhou, Theorem 5.23. -/
def TriangleLower (F : Type*) [Field F] (m : ℕ) : Prop :=
  (m:ℝ)^2 / √((m:ℝ)^2-1/4) ≤ sigma F (2*m+1)

theorem scaled_lower {F : Type*} [Field F] (hm : 1 ≤ (m:ℝ)) (h : TriangleLower F m) :
    (1:ℝ)/8 ≤ m*(sigma F (2*m+1)-m) := by
  have h0 : 0 < (m:ℝ) := by linarith
  have he : 0 < (m:ℝ)^2-1/4 := by nlinarith
  have hr := Real.sqrt_pos.mpr he
  have aux : (8*(m:ℝ)^2+1)*√((m:ℝ)^2-1/4) ≤ 8*m*(m:ℝ)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt he.le]
    nlinarith [sq_nonneg (m:ℝ)]
  unfold TriangleLower at h
  apply le_of_mul_le_mul_right _ hr
  linarith only [aux, mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp h) h0.le]

end TensorFrontier.Wire
