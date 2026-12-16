import PrimeBounds.Margins
import PrimeBounds.EdgeLabel
/-! # Strict saving at an adjacent pair -/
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

variable {i l : Vertex k} {j : Edge k}

theorem adjacent (P : SpectralPlacementPrices K X) (a : Layout k q X) (h : Neighbors i l j) :
    Margin P a (toes (A i)) (toes (B j)) (toes (A i) ∪ toes (B j))ᶜ := by
  let z := edgeSize k
  let u := z/100
  obtain ⟨hz,hz',hle,hgap⟩ := edge_props k
  have hu : 0 ≤ u := by dsimp [u,z]; positivity
  have hu' : u ≤ 1 := by dsimp [u,z]; linarith
  obtain ⟨p,hp,ht,he⟩ := h.shift q
  have cost := a.pointB_price P h hz hz' hu hp
  refine ⟨a.old (vertex q i),a.pointB j l z,a.old (u • p),?_,?_⟩
  · unfold u z at *
    linarith
  · have first := a.save_A i
    have second := a.pointB_gain h hz.le hz'
    have third := a.move hp.1 ht hu hu'
    rw [he] at third
    unfold u z at *
    linarith

end Path
end PrimeBounds
