import PrimeBounds.Gaps
import PrimeBounds.Margins

/-! # Two centers and the three-center A test -/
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

variable (P : SpectralPlacementPrices K X) (a : Layout k q X)
    {s t u : Finset (End k)}

theorem two_centers (h : Disjoint s t) (hd : Direction q (s ∪ t) (mass (s ∪ t)) (2+1/25)) :
    Margin P a s t u := by
  obtain ⟨p,hp,ht,he⟩ := hd
  obtain ⟨hz,hz',hg⟩ := step_props k
  let x := a.old (stepSize k • p)
  have hc : P.diagonal {x,x,a.center} = stepSize k := by
    rw [Finset.insert_idem,P.diagonal_pair]
    exact (a.at_origin _).trans (norm_scale hp hz.le)
  refine ⟨x,x,a.center,?_,?_⟩
  · rw [hc]; linarith
  rw [hc,a.save_center,add_zero,← a.save_union h]
  apply le_trans _ (a.move hp ht hz.le hz')
  nlinarith [mul_le_mul_of_nonneg_left he hz.le,sq_nonneg (stepSize k)]

theorem one_test {i : Vertex k}
    (hd : Direction q s (mass s + delta i) (1+1/40)) :
    Margin P a (toes (A i)) s t := by
  obtain ⟨p,hp,ht,he⟩ := hd
  obtain ⟨hz,hz',hg⟩ := step_props k
  rw [V_add,V_delta,inner_add_right] at he
  let x := a.old (vertex q i)
  let y := a.old (stepSize k • p)
  have hc := P.diagonal_triangle_le_half_perimeter x y a.center
  have h₁ : dist x a.center = 1 := (a.at_origin _).trans (norm_vertex _)
  have h₂ : dist y a.center = stepSize k := (a.at_origin _).trans (norm_scale hp hz.le)
  rw [dist_comm a.center,h₁,h₂] at hc
  refine ⟨x,y,a.center,?_,?_⟩
  · linarith [dist_triangle_right x y a.center]
  · have hd : dist x y ≤ 1 - stepSize k * ⟪p,vertex q i⟫ + (stepSize k)^2/2 :=
      (a.iso.dist_eq _ _).le.trans (short_side (norm_vertex _) hp _)
    rw [a.save_center,add_zero,show a.saving (toes (A i)) x = 2 from a.save_A _]
    have hm : stepSize k * ⟪p,V q (mass s)⟫ - width k * (stepSize k)^2 ≤ a.saving s y :=
      a.move hp ht hz.le hz'
    linarith [mul_le_mul_of_nonneg_left he hz.le]

end Path
end PrimeBounds
