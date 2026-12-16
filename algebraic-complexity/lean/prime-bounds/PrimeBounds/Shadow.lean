import PrimeBounds.Directions

/-!
# The upper-page point opposite a vertex

Under the identification of a new page with a half-ball, its
upper point is minus the old vertex with the normal coordinate
replaced by minus the amplitude.
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}

def shadow (j : Edge k) (v : Space k q) := v - v (wall j) • axis (wall j)
def reflected (j : Edge k) (v : Space k q) := shadow j v - amp • axis (wall j)

variable {j : Edge k} {v w : Space k q}

@[simp] theorem shadow_zero (j : Edge k) (v : Space k q) : shadow j v (wall j) = 0 := by
  simp [shadow]

@[simp] theorem reflected_wall (j : Edge k) (v : Space k q) :
    reflected j v (wall j) = -amp := by simp [reflected]

theorem reflected_spine (j : Edge k) {v : Space k q}
    (hv : ∀ z : Eu (Fin q), ⟪left (Axes k) z,v⟫ = 0) (z : Eu (Fin q)) :
    ⟪left (Axes k) z,reflected j v⟫ = 0 := by
  simp [reflected,shadow,inner_sub_right,real_inner_smul_right,hv,wall,rim]

theorem from_shadow {p : Space k q} (hp : p (wall j) = 0) (v : Space k q) :
    dist v p ^ 2 = dist (shadow j v) p ^ 2 + (v (wall j))^2 := by
  have e := face_sq (i:=wall j) ((shadow_zero j v).trans hp.symm) (v (wall j))
  simpa [show shadow j v + v (wall j) • axis (wall j) = v from sub_add_cancel ..] using e

theorem shadow_norm (hv : ‖v‖ = 1) (he : |v (wall j)| = amp) :
    ‖shadow j v‖^2 + amp^2 = 1 := by
  have h := from_shadow (j:=j) (p:=0) (by simp) v
  rw [dist_zero_right,dist_zero_right,hv,← sq_abs (v (wall j)),he,one_pow] at h
  exact h.symm

theorem reflected_dist (he : |v (wall j)| = amp) (hw : w (wall j) = 0) :
    dist (reflected j v) w = dist v w := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [reflected,sub_eq_add_neg,← neg_smul,face_sq ((shadow_zero j v).trans hw.symm),
    from_shadow hw v,neg_sq,← sq_abs (v (wall j)),he]

theorem reflected_norm (hv : ‖v‖ = 1) (he : |v (wall j)| = amp) : ‖reflected j v‖ = 1 := by
  rw [← dist_zero_right,reflected_dist he (by simp),dist_zero_right,hv]

theorem reflected_dot (j : Edge k) (v w : Space k q) :
    ⟪reflected j v,reflected j w⟫ = ⟪v,w⟫ - v (wall j) * w (wall j) + amp^2 := by
  simp [reflected,shadow,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs]
  ring

end Path
end PrimeBounds
