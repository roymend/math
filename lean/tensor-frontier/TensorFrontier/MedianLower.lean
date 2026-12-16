import OAI.Geometry.HyperbolicGroups.CATZeroFurther

/-!
# A four-point lower certificate that survives extension

Three distances from the apex, including the distance to the
base midpoint, certify equality in CN. This fixes the height over
the *whole* base in every extension. A second CN inequality at the
point splitting the base in the ratio of the two unknown distances
bounds the fourth point's height.
-/
noncomputable section
open OAI.HyperbolicObstruction Set
namespace TensorFrontier.Format
variable {X : Type*} [MetricSpace X] {D h K M α : ℝ}

theorem height (H : CATZero X) (A B C O : X)
    (ab : dist A B = D) (ao : dist A O = D/2) (ob : dist O B = D/2)
    (ca : dist C A = K) (cb : dist C B = K) (co : dist C O = h)
    (hk : K^2 = h^2 + D^2/4) {t : ℝ} (ht : t ∈ Icc 0 1) :
    h ≤ dist C (H.segment A B t) := by
  have he : O = H.mid A B :=
    H.eq_segment_of_dist (t := 1/2) (by norm_num) (by rw [ao,ab];ring) (by rw [ob,ab];ring)
  have hmid : dist C (H.mid A B) ^ 2 =
      (dist C A ^ 2 + dist C B ^ 2) / 2 - dist A B ^ 2 / 4 := by
    rw [← he,co,ca,cb,ab]
    linarith only [hk]
  have eq := TangentCone.cn_eq_of_log_dist H C A B
    (TangentCone.log_dist_of_midpoint_equality H C A B hmid) ht
  apply le_of_sq_le_sq _ dist_nonneg
  rw [eq,ca,cb,ab,hk]
  linarith only [sq_nonneg ((t-1/2)*D)]

theorem height_at_split (H : CATZero X) (A B z : X) (ab : dist A B = D) (hd : 0 < D) :
    ∃ t ∈ Icc (0:ℝ) 1,
      D^2+4*dist z (H.segment A B t)^2 ≤ (dist z A+dist z B)^2 := by
  let r := dist z A+dist z B
  have he : D ≤ r := ab ▸ dist_triangle_left A B z
  have hr := hd.trans_le he
  let t := dist z A/r
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg dist_nonneg hr.le,(div_le_one hr).mpr (le_add_of_nonneg_right dist_nonneg)⟩
  have hu : dist z A = t*r := (div_mul_cancel₀ _ hr.ne').symm
  have hv : dist z B = (1-t)*r := by rw [sub_mul,one_mul,← hu];unfold r;ring
  refine ⟨t,ht,?_⟩
  have cn := H.segment_cn A B z ht
  rw [hu,hv,ab] at cn
  change _ ≤ r^2
  have hp : D^2 ≤ r^2 := pow_le_pow_left₀ hd.le he 2
  linarith only [cn,mul_nonneg (sq_nonneg (1-2*t)) (sub_nonneg.mpr hp)]

private theorem support {x r : ℝ} (hm : 0 < M) (hr : 0 ≤ r)
    (hα : α^2+1/4 = M^2) (h : D^2+4*x^2 ≤ r^2) :
    α*D + x ≤ M*r := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← hα]
  linarith only [sq_nonneg (D/2-2*α*x),
    mul_le_mul_of_nonneg_left h (show 0 ≤ α^2+1/4 by positivity)]

theorem median_lower (H : CATZero X) (A B C O z : X)
    (ab : dist A B = D) (ao : dist A O = D/2) (ob : dist O B = D/2)
    (ca : dist C A = K) (cb : dist C B = K) (co : dist C O = h)
    (hk : K^2 = h^2 + D^2/4) (hd : 0 < D) (hm : 0 < M) (hα : α^2+1/4 = M^2) :
    α*D+h ≤ M*dist z A + M*dist z B + dist z C := by
  obtain ⟨t,ht,hn⟩ := height_at_split H A B z ab hd
  have l := height H A B C O ab ao ob ca cb co hk ht
  have s := support hm (add_nonneg dist_nonneg dist_nonneg) hα hn
  linarith only [s,l,dist_triangle C z (H.segment A B t),dist_comm C z]

end TensorFrontier.Format
