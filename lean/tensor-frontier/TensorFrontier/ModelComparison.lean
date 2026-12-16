import TensorFrontier.Components

/-!
# Comparing the three arithmetic models

Append a formula to a branching program by keeping its initial
value available throughout the computation. In the other direction,
all construction rules are legal for general circuits. Closure
monotonicity transfers this last comparison to the border models.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP OAI.Computability.BorderVNP
open scoped Classical BigOperators
namespace TensorFrontier
variable {F σ : Type} [Field F] {m : Model} {s d : ℕ}
  {A : Set (MvPolynomial σ F)} {p : MvPolynomial σ F}

namespace Build

theorem asCircuit (h : Build m A s p) : Build .circuit A s p := by
  induction h with
  | given a => exact given a
  | unit => exact unit _
  | nil => exact nil _
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | scale c _ i => exact i.scale c
  | var x _ i => exact i.var x
  | mul _ _ _ i j => exact mul (by decide) i j
  | share _ _ _ i j => exact share (by decide) i j
  | relax _ e i => exact i.relax e

theorem append_formula (h : Build .formula A s p) (empty : A = ∅) :
    ∀ (z : MvPolynomial σ F) (B), Build .abp B 0 z → Build .abp B s (p*z) := by
  induction h with
  | given a => exact (Set.notMem_empty _ (empty ▸ a)).elim
  | unit => exact fun z B hz => by rw [one_mul]; exact hz
  | nil => exact fun z B _ => by rw [zero_mul];exact nil _
  | add _ _ i j =>
    intro z B hz
    rw [add_mul]
    exact (i empty z B hz).add (j empty z B hz)
  | sub _ _ i j =>
    intro z B hz
    rw [sub_mul]
    exact (i empty z B hz).sub (j empty z B hz)
  | scale c _ i =>
    intro z B hz
    rw [mul_right_comm]
    exact (i empty z B hz).scale c
  | var x _ i =>
    intro z B hz
    rw [mul_right_comm]
    exact (i empty z B hz).var x
  | mul _ _ _ i j =>
    intro z B hz
    rw [mul_assoc]
    exact (share (by decide) (j empty z B hz)
      (i empty _ _ (given (Set.mem_insert _ _)))).relax (by omega)
  | share e => exact (e rfl).elim
  | relax _ e i => exact fun z B hz => (i empty z B hz).relax e

theorem asModel (h : Build .formula ∅ s p) (m : Model) : Build m ∅ s p := by
  cases m with
  | formula => exact h
  | abp => simpa using h.append_formula rfl 1 ∅ (unit _)
  | circuit => exact h.asCircuit

end Build

variable [Fintype σ]

theorem Model.border.circuit (h : m.border d s p) :
    Model.circuit.border d (2+3*Model.simBound (Fintype.card σ) s) p :=
  DegreeBorderAtMost.mono h (fun _ hc => Model.realize (Model.computes.construct hc).asCircuit)

end TensorFrontier
