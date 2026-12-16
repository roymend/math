import PrimeBounds.Movement
import PrimeBounds.Costs
/-!
# Uniform quantitative target for a single cut

All three factors together must save the price of twice the shared
bit and a small additional amount, measured in index wires.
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

def gain (k : ℕ) := 1 / (10^10 * width k)
def stepSize (k : ℕ) := 1 / (100 * width k)
def edgeSize (k : ℕ) := 1 / (100000 * width k)

theorem step_props (k : ℕ) :
    0 < stepSize k ∧ stepSize k ≤ 1 ∧
    (width k + 1/2)*(stepSize k)^2 + gain k ≤ stepSize k/40 := by
  have hw := width_one k
  have hp := width_pos k
  unfold gain stepSize
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  field_simp
  linarith

theorem edge_props (k : ℕ) :
    0 < edgeSize k ∧ edgeSize k ≤ 1 ∧
    2 + edgeSize k*(1+rho+amp^2) + (edgeSize k)^2/2 + edgeSize k/100 +
      (edgeSize k/100)^2/edgeSize k ≤ 6 ∧
    3*(edgeSize k)^2/2 + width k*(edgeSize k/100)^2 + (edgeSize k/100)^2/edgeSize k + gain k ≤
      (2*amp-1)*(edgeSize k/100) := by
  have hw := width_one k
  have hp := width_pos k
  have hz : 0 < edgeSize k := by unfold edgeSize; positivity
  have hu : edgeSize k ≤ 1 := by
    unfold edgeSize
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have e : (edgeSize k/100)^2/edgeSize k = edgeSize k/10000 := by
    field_simp
    ring
  refine ⟨hz,hu,?_,?_⟩
  · rw [e]
    unfold rho amp
    nlinarith [mul_le_mul_of_nonneg_left hu hz.le]
  · rw [e]
    unfold edgeSize gain amp
    field_simp
    linarith

variable (P : SpectralPlacementPrices K X) (a : Layout k q X)

def Margin (s t u : Finset (End k)) : Prop :=
  ∃ x y z : X, P.diagonal {x,y,z} ≤ 3 ∧
    2*P.diagonal {x,y,z} + gain k ≤ a.saving s x + a.saving t y + a.saving u z

variable {P a} {s t u : Finset (End k)}

theorem Margin.swap (h : Margin P a s t u) : Margin P a t s u := by
  obtain ⟨x,y,z,h₁,h₂⟩ := h
  refine ⟨y,x,z,?_⟩
  rw [Finset.insert_comm,add_comm (a.saving t _)]
  exact ⟨h₁,h₂⟩

theorem Margin.reverse (h : Margin P a s t u) : Margin P a s u t := by
  obtain ⟨x,y,z,h₁,h₂⟩ := h
  refine ⟨x,z,y,?_⟩
  rw [show ({x,z,y} : Finset X) = {x,y,z} by ext; simp; tauto,add_right_comm]
  exact ⟨h₁,h₂⟩

end Path
end PrimeBounds
