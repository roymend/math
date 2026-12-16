import TensorFrontier.CheapMedian
import OAI.Hierarchy.FlatPrices

/-!
# The odd-format lower bound in a spectral plane

Use the four points A, B, C and the midpoint O of AB. For height t
and base 1-t² the equal sides have length (1+t²)/2, so the
semiperimeter is already one.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.Format
open GraphPrice
variable {n d m : ℕ} {F : Type*} [Field F]
open Real OAI.Hierarchy TensorFrontier.Wire

def xy (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x,y]

theorem xy_dist (x y z w : ℝ) :
    dist (xy x y) (xy z w)^2 = (x-z)^2 + (y-w)^2 := by
  simp [xy,EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ,Real.dist_eq]

theorem triangle (hF : HasSpectralFlat F 2) (hm : 1 ≤ m) {α t : ℝ}
    (ha : α^2+1/4 = (m:ℝ)^2) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    α*(1-t^2)+t ≤ sigma F (2*m+1) := by
  obtain ⟨P⟩ := hF
  let D := 1-t^2
  let K := (1+t^2)/2
  have hD : 0 < D := by unfold D; nlinarith [ht.1,ht.2]
  have hK : 0 < K := by unfold K;positivity
  have he : K^2 = t^2+D^2/4 := by unfold K D;ring
  apply lower_from_four m (xy (-D/2) 0) (xy (D/2) 0) (xy 0 t) (xy 0 0)
    P hm _ _ _ _ _ _ he hD (by unfold D K;ring) ha
  all_goals
    have := ht.1
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [xy_dist]
    ring

/-- Zhou, Theorem 5.23, without assuming the general capacity identity. -/
theorem triangle_lower (hF : HasSpectralFlat F 2) (hm : 1 ≤ m) : TriangleLower F m := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  let α := √((m:ℝ)^2-1/4)
  have hα : α^2+1/4 = (m:ℝ)^2 := by
    unfold α
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hp : 1/2 < α := by nlinarith [show 0 ≤ α from Real.sqrt_nonneg _]
  have h0 : 0 < α := by linarith
  have ht : 1/(2*α) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  unfold TriangleLower
  refine le_trans (le_of_eq ?_) (triangle hF hm hα ht)
  change (m:ℝ)^2/α = _
  rw [← hα]
  field_simp
  ring

end TensorFrontier.Format

namespace TensorFrontier.Wire
open OAI.Hierarchy

/-- The lower bound only requires a two-dimensional spectral flat.
The upper bound does not require the flat. -/
theorem growth_of_plane {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (F : Type*) [Field F], HasSpectralFlat F 2 →
      1/8 ≤ (m:ℝ)*(sigma F (2*m+1)-m) ∧
      (m:ℝ)*(sigma F (2*m+1)-m) ≤ 5/16+ε := by
  obtain ⟨M,hM⟩ := choose_budget hε
  refine ⟨M,fun m hm F _ hF => ?_⟩
  obtain ⟨c,L,b⟩ := hM m hm
  have hu : 1 ≤ (m:ℝ) := by linarith [b.large]
  exact ⟨scaled_lower hu (Format.triangle_lower hF (by exact_mod_cast hu)),sigma_upper b⟩

end TensorFrontier.Wire
