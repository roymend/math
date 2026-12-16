import PrimeBounds.Crossing
import PrimeBounds.Live
/-! # The two orientations of an adjacent pair -/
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

def Neighbors (i l : Vertex k) (j : Edge k) : Prop :=
  (i = j.castSucc ∧ l = j.succ) ∨ (i = j.succ ∧ l = j.castSucc)
variable {i l : Vertex k} {j : Edge k}

theorem Neighbors.first_abs (h : Neighbors i l j) :
    |vertex q i (wall j)| = amp := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [abs_of_pos amp_pos]

theorem Neighbors.second_abs (h : Neighbors i l j) :
    |vertex q l (wall j)| = amp := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [abs_of_pos amp_pos]

theorem Neighbors.dot (h : Neighbors i l j) :
    ⟪reflected j (vertex q i),reflected j (vertex q l)⟫ = rho + amp^2 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [reflected_dot,vertex_neighbors,wall_left,wall_right]
    ring
  · rw [real_inner_comm,reflected_dot,vertex_neighbors,wall_left,wall_right]
    ring

theorem Neighbors.remainder (h : Neighbors i l j) :
    mass (toes (A i) ∪ toes (B j))ᶜ = delta l - delta i := by
  have hd : Disjoint (toes (A i)) (toes (B j)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨(_|r),b⟩ h₁ h₂
    · simp at h₁
    simp at h₁
    simp [h₁] at h₂
  rw [mass_compl,mass_union hd,mass_A,mass_B]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> abel

def Across (j : Edge k) (p : Space k q) : Prop :=
  ‖p‖ = 1 ∧ ∀ x : Space k q, x (wall j) = 0 → ⟪p,x⟫ = 0

theorem Neighbors.shift (h : Neighbors i l j) (q : ℕ) :
    ∃ p : Space k q, Across j p ∧ Tangent (toes (A i) ∪ toes (B j))ᶜ p ∧
      ⟪p,V q (mass (toes (A i) ∪ toes (B j))ᶜ)⟫ = 2*amp := by
  have h0 (r : Edge k) (b : Bool) (hm : (some (B r),b) ∈ (toes (A i) ∪ toes (B j))ᶜ) :
      wall (q:=q) r ≠ wall j := by
    intro he
    have hn : r ≠ j := by simpa using hm
    exact hn (wall_inj he)
  rw [h.remainder,V_sub,V_delta,V_delta]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨-axis (wall j),⟨by simp,fun x hx => by simp [inner_neg_left,hx]⟩,?_,?_⟩
    · intro r b hm
      simp [h0 r b hm]
    · simp [inner_neg_left]
      ring
  · refine ⟨axis (wall j),⟨by simp,fun x hx => by simp [hx]⟩,?_,?_⟩
    · intro r b hm
      simp [h0 r b hm]
    · simp
      ring

theorem Layout.edge_saving (a : Layout k q X) (h : Neighbors i l j) (x : X) :
    a.saving (toes (B j)) x =
      (1 - dist (a.placed j i) x) + (1 - dist (a.placed j l) x) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [saving,toes,add_comm] <;> ring

end Path
end PrimeBounds
