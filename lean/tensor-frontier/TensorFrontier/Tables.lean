import TensorFrontier.FullSupport
import OAI.Hierarchy.GraphWireCoefficients
import OAI.Hierarchy.ABPFirstCutRegroup

/-!
# Arbitrarily weighted table products and their entries on the edge ends
-/

noncomputable section
open OAI OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.State
open IncidenceGraph ABPFirstCut MvPolynomial
variable {F : Type} [Field F] (G : IncidenceGraph) {q : ℕ}

/-- A separate scalar for *every* global labeling. -/
def tableSum (w : (G.E → Fin q) → F) : MvPolynomial (G.TableVar q) F :=
  ∑ a, C (w a) * G.assignmentMonomial F a

def portTensor (p : MvPolynomial (G.TableVar q) F) (x : G.E × Bool → Fin q) :
    AlgebraicClosure F :=
  slotCoeff (G.portAssignment x) univ (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p)

theorem port_ne (p : MvPolynomial (G.TableVar q) F) (x : G.E × Bool → Fin q) :
    portTensor G p x ≠ 0 ↔ p.coeff (slotExponent (G.portAssignment x) univ) ≠ 0 := by
  simp only [portTensor,slotCoeff,coeff_map,map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]

theorem weighted_coeff (w : (G.E → Fin q) → F) (a : G.E → Fin q) :
    (tableSum G w).coeff (G.assignmentExponent a) = w a := by
  simp only [tableSum,coeff_sum,assignmentMonomial_eq_monomial,coeff_C_mul,coeff_monomial,
    G.assignmentExponent_injective.eq_iff]
  simp

theorem full_table (w : (G.E → Fin q) → F) (hn : ∀ a, w a ≠ 0) :
    FullOn univ (portTensor G (tableSum G w)) := by
  constructor
  · intro y hy e _
    apply (G.exists_labeling_iff_port_eq y).mp _ e
    by_contra no
    apply (port_ne G _ _).mp hy
    simp only [tableSum,coeff_sum,assignmentMonomial_eq_monomial,coeff_C_mul,coeff_monomial]
    apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right, mul_zero]
    intro eq
    rw [← slotExponent_graph_assignment, slotExponent_univ_injective.eq_iff] at eq
    exact no ⟨a,fun v e => congrFun (congrFun eq v) e⟩
  · intro z
    let y : G.E × Bool → Fin q := fun i => z i.1
    refine ⟨y, (port_ne G _ y).mpr ?_,fun _ _ => rfl⟩
    have h : G.portAssignment y = (fun v (e : G.Incident v) => z e.val) := by
      funext v e
      simp only [portAssignment,portAssemble,incidentPortEquiv,Equiv.coe_fn_mk,y]
      split <;> rfl
    rw [h,slotExponent_graph_assignment,weighted_coeff]
    exact hn z

end TensorFrontier.State
