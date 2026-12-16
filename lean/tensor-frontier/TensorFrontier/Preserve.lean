import TensorFrontier.CliqueProjection
import OAI.Hierarchy.DegreeBorderProjection
import OAI.Hierarchy.ProjectionModel
import OAI.Hierarchy.FormulaProjection

/-! # Size and degree-border cost of the clique projection -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
open OAI.Computability.BorderVNP
namespace Model
variable {F K σ τ : Type} [Field F] [Field K] [Fintype σ] [Fintype τ]
  {m : Model} {s t d D : ℕ} {p : MvPolynomial σ F}


theorem computes.project (h : m.computes s p) (φ : Projection F σ τ) :
    m.computes s (φ.hom p) := by
  cases m with
  | formula => exact HasFormula.project h φ
  | abp => exact HasABP.project h φ
  | circuit => exact (circuitSize_projection_le φ p).trans h

theorem border.project (h : m.border D s p) (φ : Projection F σ τ)
    (hom : p.IsHomogeneous D) (le : D ≤ t) (d : ℕ) :
    m.border d (singleCost s t) (φ.hom p) :=
  DegreeBorderAtMost.projection φ hom h
    (fun _ hc => (computes.component hc le).project _)

end Model
namespace Clique

variable {F : Type} [Field F] {n k d q s : ℕ}
  {G : IncidenceGraph} {m : Model}

def simple (F : Type) [Field F] (f : G.TableVar q ↪ Fin n) :
    Projection F (Var n) (G.TableVar q)
  | .inl i => if h : valid f i then .inl h.code.choose else .inr 0
  | .inr (i,j) => .inr (if compatible f i j then 1 else 0)

theorem simple_eq (F : Type) [Field F] (f : G.TableVar q ↪ Fin n)
    (p : MvPolynomial (Var n) F) :
    (simple F f).hom p = aeval (projection F f) p := by
  have eq (x : Var n) : (simple F f x).elim X C = projection F f x := by
    rcases x with i|⟨i,j⟩ <;> rw [simple,projection] <;> split <;> simp
  unfold Projection.hom
  simp only [eq]
  rfl

theorem reduce (f : G.TableVar q ↪ Fin n) {w : Finset (Fin n) → F}
    (h : m.border (deg (Fintype.card G.V)) s (weighted (Fintype.card G.V) w))
    (le : deg (Fintype.card G.V) ≤ d) :
    m.border (Fintype.card G.V) (Model.singleCost s d) (State.tableSum G (w ∘ display f)) := by
  have b := h.project (simple F f) (homogeneous _ _) le (Fintype.card G.V)
  rwa [simple_eq,projection_eq] at b

end Clique
end TensorFrontier
