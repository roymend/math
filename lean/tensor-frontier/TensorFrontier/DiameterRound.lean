import TensorFrontier.FourMass

/-!
# Rounding every point towards a common diameter pair

Ptolemy and the four-label test imply a linear error bound in terms
of any one incident edge. All vertices round to the same two sites.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} [Fintype V] [Fintype W] {d : V → V → ℝ} {u v x y z P Q : V}

open Valid

def Diameter (d : V → V → ℝ) (P Q : V) : Prop := ∀ i j, d i j ≤ d P Q

omit [Fintype V] in
theorem has_diameter [Finite V] [Nonempty V] (d : V → V → ℝ) :
    ∃ P Q, Diameter d P Q := by
  let := Fintype.ofFinite V
  obtain ⟨⟨P,Q⟩,_,e⟩ := exists_max_image (univ : Finset (V × V)) (Function.uncurry d)
    univ_nonempty
  exact ⟨P,Q,fun i j => e (i,j) (mem_univ _)⟩

def target (P Q : V) (b : Bool) := if b then P else Q

def near (d : V → V → ℝ) (P Q x : V) : Bool := decide (d x P ≤ d x Q)

namespace Valid

theorem auxiliary (h : Valid d) (diam : Diameter d P Q) (v : V)
    (less : d u P ≤ d u Q) :
    d P Q + d u v ≤ d u Q + d v P + d v Q := by
  rcases (h.nonneg u P).eq_or_lt with zero|pos
  · linarith only [zero,h.tri P u Q,h.sym u P,h.tri u P v,h.sym P v,h.nonneg v Q]
  by_contra! bad
  have a : 0 < d u v - d u Q := by
    linarith only [bad,h.tri P v Q,h.sym P v]
  have b : 0 < d P Q - d v P := by
    linarith only [bad,h.tri u Q v,h.sym v Q]
  have left := mul_le_mul_of_nonneg_right (diam u P) a.le
  have right := mul_le_mul_of_nonneg_right less b.le
  have gt := mul_lt_mul_of_pos_left bad pos
  linarith only [left,right,gt,h.ptolemy u P v Q]

theorem endpoint (h : Valid d) (diam : Diameter d P Q) (v : V)
    (less : d u P ≤ d u Q) : d u P ≤ 4*defect d u v := by
  have le := h.auxiliary diam v less
  unfold defect
  linarith only [h.four u v P Q,le,diam u v]

theorem rounding (h : Valid d) (diam : Diameter d P Q) (u v : V) :
    d u (target P Q (near d P Q u)) ≤ 4*defect d u v := by
  by_cases le : d u P ≤ d u Q
  · simpa [target,near,le] using h.endpoint diam v le
  have swap : Diameter d Q P := fun i j => (diam i j).trans_eq (h.sym P Q)
  simpa [target,near,le] using h.endpoint swap v (le_of_not_ge le)

end Valid

end TensorFrontier.Cubic
