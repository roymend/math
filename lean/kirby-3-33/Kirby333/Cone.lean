import Kirby333.Spaces

/-! Explicitly extend a nullhomotopic sphere map over the closed ball. -/
noncomputable section
namespace Kirby333

def rim : C(Sphere,Ball) := ContinuousMap.inclusion Metric.sphere_subset_closedBall

theorem unit_norm (u : Sphere) : ‖u.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using u.property

theorem scale_norm (t : unitInterval) (u : Sphere) :
    ‖t.val • u.val‖ = t.val := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1, unit_norm, mul_one]

def radial : C(unitInterval × Sphere,Ball) :=
  ⟨fun x => ⟨x.1.val • x.2.val, by
    rw [Metric.mem_closedBall,dist_zero_right,scale_norm]
    exact x.1.property.2⟩, by fun_prop⟩

theorem radial_onto : Function.Surjective radial := by
  intro x
  by_cases e : x.val = 0
  · let u : Sphere := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
    exact ⟨(0,u), Subtype.ext (by change (0 : ℝ) • u.val = x.val; rw [zero_smul,e])⟩
  have n := norm_ne_zero_iff.mpr e
  let r : unitInterval := ⟨‖x.val‖,norm_nonneg _,by
    simpa only [Metric.mem_closedBall,dist_zero_right] using x.property⟩
  let u : Sphere := ⟨‖x.val‖⁻¹ • x.val,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ n]⟩
  exact ⟨(r,u),Subtype.ext (smul_inv_smul₀ n x.val)⟩

theorem cone {Z : Type} [TopologicalSpace Z] (f : C(Sphere,Z)) (z : Z)
    (h : f.Homotopic (ContinuousMap.const _ z)) :
    ∃ a : C(Ball,Z), a.comp rim = f := by
  obtain ⟨H⟩ := h.symm
  have q := radial.continuous.isClosedMap.isQuotientMap radial.continuous radial_onto
  have dep : Function.FactorsThrough H radial := by
    rintro ⟨t,x⟩ ⟨s,y⟩ e
    have eq : t.val • x.val = s.val • y.val := congrArg Subtype.val e
    have et : t = s := Subtype.ext (by
      rw [← scale_norm t x,← scale_norm s y,eq])
    subst s
    by_cases h0 : t.val = 0
    · have ez : t = 0 := Subtype.ext h0
      subst t
      rw [H.apply_zero,H.apply_zero]
      rfl
    · have ex : x = y := Subtype.ext (smul_right_injective E h0 eq)
      rw [ex]
  let c : C(unitInterval × Sphere,Z) := ⟨H,H.continuous⟩
  refine ⟨q.lift c dep, ?_⟩
  apply ContinuousMap.ext
  intro u
  have ru : rim u = radial (1,u) :=
    Subtype.ext (show u.val = (1 : ℝ) • u.val by rw [one_smul])
  rw [ContinuousMap.comp_apply,ru]
  exact (DFunLike.congr_fun (q.lift_comp c dep) (1,u)).trans (H.apply_one u)

end Kirby333
