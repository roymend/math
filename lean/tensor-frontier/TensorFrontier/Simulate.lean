import TensorFrontier.FormulaBuild
import TensorFrontier.CircuitBuild
import TensorFrontier.ABPBuild
import TensorFrontier.CircuitSubst
import TensorFrontier.ABPSubst
import OAI.Hierarchy.ModelMap
import OAI.Hierarchy.FormulaHomogeneous
import OAI.Hierarchy.ABPHomogeneousComponent
import OAI.Computability.BorderVNP.ModelHomogenize

/-! # Explicit size bounds in all three models -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
open Build OAI.Computability.BorderVNP
namespace Model
variable {F σ τ : Type} [Field F] [Fintype σ] [Fintype τ]
  {m : Model} {s t d D : ℕ} {p : MvPolynomial σ F}

theorem computes.mono (h : m.computes s p) (le : s ≤ t) : m.computes t p := by
  cases m with
  | formula =>
    obtain ⟨f,hf,hh⟩ := h
    exact ⟨f,hf,hh.trans le⟩
  | abp =>
    obtain ⟨f,hf,hh⟩ := h
    exact ⟨f,hf,hh.trans le⟩
  | circuit => exact Nat.le_trans h le

theorem border.mono (h : m.border d s p) (le : s ≤ t) : m.border d t p :=
  DegreeBorderAtMost.mono h (fun _ hc => computes.mono hc le)

theorem realize (h : Build m ∅ s p) : m.computes (2+3*s) p := by
  cases m with
  | circuit => exact h.circuit
  | abp => exact h.abp
  | formula =>
    obtain ⟨f,e,l⟩ := h.formula (by simp)
    exact ⟨f,e,by omega⟩

theorem computes.map {K : Type} [Field K] (h : m.computes s p) (f : F →+* K) :
    m.computes s (MvPolynomial.map f p) := by
  cases m with
  | circuit => exact (circuitSize_map_le f p).trans h
  | formula => exact hasFormula_map f h
  | abp => exact hasABP_map f h

theorem computes.substitute (h : m.computes s p) (y : σ → MvPolynomial τ F)
    (hy : ∀ i, (y i).totalDegree ≤ 2) :
    Build m ∅ (simCost τ s) (aeval y p) := by
  cases m with
  | formula =>
    obtain ⟨f,rfl,hf⟩ := h
    exact (tree_sub y hy f).relax (simCost_mono hf)
  | abp =>
    obtain ⟨f,rfl,hf⟩ := h
    apply (abp_sub y hy f).relax
    have le : f.rows.edgeCount ≤ s := (Nat.le_add_left ..).trans hf
    exact (Nat.mul_le_mul le (show labelCost τ + 1 ≤ work τ by unfold work; omega)).trans
      (Nat.le_add_right ..)
  | circuit =>
    obtain ⟨n,hn,f,rfl⟩ := circuitSize_le_iff.mp h
    exact (circuit_sub y hy f).relax (simCost_mono hn)

theorem computes.construct (h : m.computes s p) : Build m ∅ (simCost σ s) p := by
  simpa using h.substitute (fun i => (X i : MvPolynomial σ F)) (fun i => by simp)

def singleCost (s D : ℕ) := (s+2)*(2*s+3) + 2*(D+1)^2*s

theorem computes.component [Infinite F] (h : m.computes s p) (hd : d ≤ D) :
    m.computes (singleCost s D) (homogeneousComponent d p) := by
  cases m with
  | formula =>
    exact computes.mono (m := .formula) (HasFormula.homogeneousComponent h d) (Nat.le_add_right ..)
  | abp =>
    apply computes.mono (m := .abp) (HasABP.homogeneousComponent h d)
    exact (show (s+2)^2 ≤ (s+2)*(2*s+3) by nlinarith).trans (Nat.le_add_right ..)
  | circuit =>
    exact (circuitSize_homogeneousComponent_le d p).trans
      ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hd) 2))
        (show circuitSize p ≤ s from h)).trans (Nat.le_add_left ..))

end Model
end TensorFrontier
