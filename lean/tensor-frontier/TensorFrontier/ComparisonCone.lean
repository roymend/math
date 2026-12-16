import TensorFrontier.AngleWeights
import TensorFrontier.ComparisonSpace
import Mathlib.Analysis.Real.Sqrt

/-!
# A cone from a link with sine comparison

Only the angular data below are needed. The resulting construction
provides the metric space and the full CAT(0) arcs, without a gluing
or cone theorem as a premise.
-/
noncomputable section
open Set Real
namespace TensorFrontier.Angles

structure Link (D : Type*) where
  angle : D → D → ℝ
  range : ∀ x y, angle x y ∈ Icc 0 π
  symm : ∀ x y, angle x y = angle y x
  sep : ∀ x y, angle x y = 0 ↔ x = y
  far : ∀ x y, angle x y = π → ∀ z, cos (angle z x) + cos (angle z y) ≤ 0
  near : ∀ x y, 0 < angle x y → angle x y < π →
    ∀ t ∈ Icc 0 (angle x y), ∃ p, ∀ z,
      sin (angle x y - t) * cos (angle z x) + sin t * cos (angle z y) ≤
        sin (angle x y) * cos (angle z p)

variable {D : Type*} (L : Link D)

theorem Link.combine (x y : D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ (u : D) (r : ℝ), 0 ≤ r ∧ r^2 = a^2+b^2+2*a*b*cos (L.angle x y) ∧
      ∀ z, a*cos (L.angle z x) + b*cos (L.angle z y) ≤ r*cos (L.angle z u) := by
  obtain ⟨hn,hp⟩ := L.range x y
  rcases hn.eq_or_lt with h|h
  · obtain rfl := (L.sep x y).mp h.symm
    refine ⟨x,a+b,add_nonneg ha hb,?_,fun z => le_of_eq (by ring)⟩
    rw [← h,cos_zero]
    ring
  rcases hp.eq_or_lt with e|e
  · have k := L.far x y e
    rw [e,cos_pi]
    rcases le_total a b with h|h
    · refine ⟨y,b-a,sub_nonneg.mpr h,by ring,fun z => ?_⟩
      linarith only [mul_nonpos_of_nonneg_of_nonpos ha (k z)]
    · refine ⟨x,a-b,sub_nonneg.mpr h,by ring,fun z => ?_⟩
      linarith only [mul_nonpos_of_nonneg_of_nonpos hb (k z)]
  obtain ⟨t,ht,r,hr,e₁,e₂,er⟩ := resultant ha hb h e
  obtain ⟨u,hu⟩ := L.near x y h e t ht
  refine ⟨u,r,hr,er,fun z => ?_⟩
  apply le_of_mul_le_mul_left _ (sin_pos_of_pos_of_lt_pi h e)
  linarith only [mul_le_mul_of_nonneg_left (hu z) hr,
    congrArg (fun a => a * cos (L.angle z x)) e₁,
    congrArg (fun a => a * cos (L.angle z y)) e₂]

/-- Fix the name of the tip, so the coordinates of a cone point are unique. -/
@[ext] structure Cone (o : D) where
  r : ℝ
  u : D
  nn : 0 ≤ r
  tip : r = 0 → u = o

namespace Cone
variable {o : D}

def ray (o u : D) (r : ℝ) (hr : 0 ≤ r) : Cone o :=
  ⟨r, if r = 0 then o else u, hr, by intro h; simp [h]⟩

def unit (o u : D) : Cone o := ⟨1,u,one_pos.le,by norm_num⟩

def square (L : Link D) (x y : Cone o) :=
  x.r^2 + y.r^2 - 2*x.r*y.r*cos (L.angle x.u y.u)

theorem sq_lower (x y : Cone o) : (x.r-y.r)^2 ≤ square L x y := by
  unfold square
  have h := mul_le_mul_of_nonneg_left (cos_le_one (L.angle x.u y.u))
    (mul_nonneg x.nn y.nn)
  linarith only [h]

theorem sq_zero (x y : Cone o) : square L x y = 0 ↔ x = y := by
  constructor
  · intro h
    have e : x.r = y.r := by
      have a := sq_lower L x y
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (a.trans_eq h) (sq_nonneg _)))
    apply Cone.ext e
    rcases x.nn.eq_or_lt with hz|hp
    · rw [x.tip hz.symm,y.tip (e.symm.trans hz.symm)]
    apply (L.sep _ _).mp
    obtain ⟨hn,hπ⟩ := L.range x.u y.u
    by_contra hne
    have hc := strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      ⟨hn,hπ⟩ (lt_of_le_of_ne hn (Ne.symm hne))
    rw [cos_zero] at hc
    unfold square at h
    rw [← e] at h
    linarith only [h,mul_pos (pow_pos hp 2) (sub_pos.mpr hc)]
  · rintro rfl
    rw [square,(L.sep _ _).mpr rfl,cos_zero]
    ring

def gap (L : Link D) (x y : Cone o) := √(square L x y)

theorem gap_sq (x y : Cone o) : gap L x y ^ 2 = square L x y :=
  sq_sqrt ((sq_nonneg _).trans (sq_lower L x y))

theorem ray_sq (z : Cone o) (u : D) {r : ℝ} (hr : 0 ≤ r) :
    square L z (ray o u r hr) = z.r^2 + r^2 - 2*z.r*r*cos (L.angle z.u u) := by
  by_cases h : r = 0 <;> simp [square,ray,h]

def comparison (L : Link D) (o : D) : ComparisonSpace (Cone o) where
  d := gap L
  nn _ _ := sqrt_nonneg _
  symm x y := by
    unfold gap square
    rw [L.symm x.u y.u]
    congr 1
    ring
  sep x y := by
    rw [← sq_eq_zero_iff, gap_sq, sq_zero]
  mix x y t ht := by
    obtain ⟨u,r,hr,e,h⟩ := L.combine x.u y.u (mul_nonneg (sub_nonneg.mpr ht.2) x.nn)
      (mul_nonneg ht.1 y.nn)
    refine ⟨ray o u r hr,fun z => ?_⟩
    simp only [gap_sq]
    rw [ray_sq]
    unfold square
    linarith only [e,mul_le_mul_of_nonneg_left (h z.u) z.nn]

theorem cat (o : D) : letI := (comparison L o).metric; CAT0 (Cone o) :=
  (comparison L o).cat0

theorem unit_dist (o x y : D) :
    letI := (comparison L o).metric
    dist (unit o x) (unit o y) = √(2 - 2*cos (L.angle x y)) := by
  change √((1:ℝ)^2+1^2-2*1*1*cos (L.angle x y)) = _
  norm_num

end Cone
end TensorFrontier.Angles
