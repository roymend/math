import TensorFrontier.CAT
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

/-!
# The comparison condition in real inner product spaces

We include the direct verification to obtain a version of the polygon
statement in the ordinary Euclidean plane without geometric hypotheses.
-/
noncomputable section
namespace TensorFrontier
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem line_dist (x a z : E) (t : ℝ) (hz : ‖z‖ = 1) :
    dist x (a + t • z)^2 =
      ‖x-a‖^2 - 2*t*inner ℝ (x-a) z + t^2 := by
  rw [dist_eq_norm,← sub_sub,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,hz,mul_one,sq_abs]
  ring

theorem inner_cat_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    CAT0 E := by
  intro a b
  rcases eq_or_ne a b with rfl|hne
  · refine ⟨⟨fun _ => a,rfl,rfl,?_,?_⟩⟩
    · intro u hu v hv
      simp at hu hv
      simp [hu,hv]
    · intro x u hu v hv t ht
      simp at hu hv
      rw [hu,hv]
      exact le_of_eq (by ring)
  have d := dist_pos.mpr hne
  let z := (dist a b)⁻¹ • (b-a)
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,dist_comm b a,
      inv_mul_cancel₀ d.ne']
  refine ⟨⟨fun t => a + t • z,by simp,?_,?_,?_⟩⟩
  · unfold z
    rw [smul_smul,mul_inv_cancel₀ d.ne',one_smul,add_sub_cancel]
  · intro u _ v _
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,hz,mul_one,Real.norm_eq_abs]
  · intro x u _ v _ t _
    rw [line_dist _ _ _ _ hz,line_dist _ _ _ _ hz,line_dist _ _ _ _ hz]
    exact le_of_eq (by ring)

end TensorFrontier
