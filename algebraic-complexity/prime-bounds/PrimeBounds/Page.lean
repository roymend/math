import PrimeBounds.Shadow
/-!
# One additional page

Only the metric on the half-ball, agreement on the wall, unit
tips over the spine, and the opposite-distance identity are needed.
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
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}

def Normal (v : Space k q) := ∀ z : Eu (Fin q), ⟪left (Axes k) z,v⟫ = 0

structure Page (f : Space k q → X) (j : Edge k) where
  point : Space k q → X
  iso : ∀ {u v : Space k q}, 0 ≤ u (wall j) → 0 ≤ v (wall j) → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    dist (point u) (point v) = dist u v
  agree : ∀ {u : Space k q}, u (wall j) = 0 → ‖u‖ ≤ 1 → point u = f u
  tip : ∀ {v : Space k q}, ‖v‖ = 1 → Normal v → 0 ≤ v (wall j) →
    Tip (f ∘ left (Axes k)) (point v) 1
  opposite : ∀ {v : Space k q}, ‖v‖ = 1 → |v (wall j)| = amp →
    dist (f v) (point (-reflected j v)) = 2

variable {f : Space k q → X} {j : Edge k}

def Page.map (d : Page f j) {g : X → Y} (h : Isometry g) : Page (g ∘ f) j where
  point := g ∘ d.point
  iso hu hv hu' hv' := (h.dist_eq _ _).trans (d.iso hu hv hu' hv')
  agree hu hv := congrArg g (d.agree hu hv)
  tip hv hn hi := (d.tip hv hn hi).map h
  opposite hv he := (h.dist_eq _ _).trans (d.opposite hv he)

theorem antipode (d : Opened P Q (shift f (wall j))) (hY : CATZero Y)
    (hf : Isometry f) {v : Space k q} (hv : ‖v‖ = 1) (he : |v (wall j)| = amp) :
    dist (d.old.map (f v)) (d.unitPage (-reflected j v)) = 2 := by
  have hh := shadow_norm hv he
  have hp : ‖shadow j v‖ < 1 := by nlinarith [sq_pos_of_pos amp_pos]
  have hn : ‖-shadow j v‖ ≤ 1 := by simpa using hp.le
  have h := d.normal hY (f v) (shadow_zero j v) hp
    (by simp : (-shadow j v) (wall j) = 0) hn amp_pos.le ⟨amp_pos.le,amp_lt.le⟩ (by
      intro z hz
      rw [hf.dist_eq,dist_comm,from_shadow hz v,← sq_abs (v (wall j)),he,dist_comm])
  have eq : -reflected j v = -shadow j v + amp • axis (wall j) := by unfold reflected; abel
  rw [eq]
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [h,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith

def attachPage (d : Opened P Q (shift f (wall j))) (hY : CATZero Y)
    (hf : Isometry f) : Page (d.old.map ∘ f) j where
  point := d.unitPage
  iso := d.unitPage_dist
  agree := d.unitPage_agree
  tip hv hn hi := by
    have h := d.tip (left_iso (J:=Axes k) (I:=Fin q)) (left_zero ..)
      (fun _ => rfl) hv hn hi (a:=1) ⟨zero_le_one,le_rfl⟩
    simpa only [one_smul,Function.comp_assoc] using h
  opposite := antipode d hY hf

end Path
end PrimeBounds
