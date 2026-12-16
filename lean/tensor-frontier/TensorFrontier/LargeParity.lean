import TensorFrontier.ParityHardness

/-!
# Forcing arbitrarily large output graphs in the parity reduction

The repeat count used by the regularization can be arbitrarily large
without changing the alphabet of the cubic output or its separator.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

open Hardness

def Large (c : ℚ) (N : ℕ) : Problem (Symbol (Fin 3)) := fun w b =>
  Sized c w b ∧ N ≤ (w.filterMap Hardness.tally).length

theorem large_hard (pcp : Bounded.HastadInput) (c : ℚ) (hc : 0 < c) (N : ℕ) :
    NPHard (Large c N) := by
  obtain ⟨R,avail⟩ := twelve
  obtain ⟨r,big,pos,hard⟩ := Bounded.regularize pcp 12 c hc (max R N)
  obtain ⟨W⟩ := avail r ((le_max_left _ _).trans big)
  have : Finite (Letter r 12) := Fintype.finite inferInstance
  apply hard.map (translate W)
  intro w b hw
  refine ⟨sized pos W w b hw,?_⟩
  obtain ⟨n,p,P,hn,rfl,_⟩ := hw
  rw [P.translated W,count_size,vertices]
  have ht : 1 ≤ order 12 * n := Nat.mul_pos (by decide) hn
  exact ((le_max_right R N).trans big).trans
    ((one_mul r).symm.le.trans (Nat.mul_le_mul_right r ht))

end TensorFrontier.Cubic.Parity
