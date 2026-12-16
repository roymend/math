import PrimeBounds.DoubleFinite
import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
import OAI.LinearAlgebra.SpectralBooks.BookIndependence
import OAI.LinearAlgebra.SpectralBooks.DiagonalMonotonicity

/-! # What survives in a relative double -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]


variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}

theorem privateMidpoint {a b m u : Y}
    (H : CATZero Y) (hu : 2 * dist a u = dist a b) (hv : 2 * dist u b = dist a b)
    (ha : 2 * dist m a ≤ dist a b) (hb : 2 * dist m b ≤ dist a b) :
    m = u := by
  have h := H.cn_of_dist (x := a) (y := b) (p := u) m
    (t := 1/2) (by constructor <;> norm_num) (by linarith) (by linarith)
  have h₁ := pow_le_pow_left₀ (by positivity) ha 2
  have h₂ := pow_le_pow_left₀ (by positivity) hb 2
  by_contra hx
  have h₃ := sq_pos_of_pos (dist_pos.mpr hx)
  linarith only [h,h₁,h₂,h₃]

namespace DoubleAt
variable {S T : Finset X} {o : X} (D : DoubleAt P Q S T o)

theorem midpoint (ho : o ∈ T) (hTS : T ⊆ S)
    {u v : X} (hu : u ∈ T) (hv : v ∈ T)
    (huv : 2 * dist o u = dist o v) (hvu : 2 * dist u v = dist o v) :
    D.old u = D.fresh u := by
  obtain ⟨Z,mZ,R,⟨e⟩,_,H⟩ := Q.exists_complete_catZero_extension
  obtain ⟨m,h₁,h₂,h₃⟩ := D.middle v hv
  rw [dist_comm v o] at h₁ h₂ h₃
  apply e.isometry.injective
  apply Eq.trans (b := e.map m)
  · symm
    apply privateMidpoint (a := e.map (D.old o)) (b := e.map (D.old v)) H
    all_goals simp only [e.isometry.dist_eq, Keeps.dist_eq D.left (hTS ho) (hTS hu),
      Keeps.dist_eq D.left (hTS hu) (hTS hv), Keeps.dist_eq D.left (hTS ho) (hTS hv)]; assumption
  · rw [D.center] at h₁
    apply privateMidpoint (a := e.map (D.fresh o)) (b := e.map (D.fresh v)) H
    all_goals simp only [e.isometry.dist_eq, Keeps.dist_eq D.right ho hu,
      Keeps.dist_eq D.right hu hv, Keeps.dist_eq D.right ho hv]; assumption

/-- The full marginal survives after enlarging the old set or removing
redundant grid sites. -/
theorem growth {A B : Finset X} (hA : A ⊆ S) (ha : A.Nonempty)
    (hB : B ⊆ T) (hb : B.Nonempty) (he : P.diagonal B = P.diagonal T) :
    2 * P.diagonal A + P.diagonal B ≤
     2 * Q.diagonal (A.image D.old ∪ B.image D.fresh) := by
  have hdec := intersectingSubmodular_union_increment Q.intersectingSubmodular
    (fun _ _ _ h => Q.diagonal_mono h) (ha.image D.old) (Finset.image_mono _ hA)
    (T.image D.fresh)
  have hzero := intersectingSubmodular_union_increment Q.intersectingSubmodular
    (fun _ _ _ h => Q.diagonal_mono h) (hb.image D.fresh)
    (Finset.subset_union_right (s₁ := A.image D.old)) (T.image D.fresh)
  rw [Finset.union_assoc, Finset.union_eq_right.mpr (Finset.image_mono _ hB),
    Keeps.diag D.right _ hB,
    Keeps.diag D.right _ (Finset.Subset.refl T)] at hzero
  rw [Keeps.diag D.left _ (Finset.Subset.refl S), Keeps.diag D.left _ hA] at hdec
  linarith only [hdec,hzero,D.joint,he]

end DoubleAt
end PrimeBounds
