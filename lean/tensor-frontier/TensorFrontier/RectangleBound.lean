import OAI.LinearAlgebra.MatrixExponent.FieldFormula
import OAI.LinearAlgebra.MatrixExponent.FieldExtension
import TensorFrontier.RankTransfer
import TensorFrontier.AllPolygon

/-!
# Tomar's Conjecture 10.3 for asymptotic tensor rank

The grouped rectangular matrix gives a lower bound. The metric
bound controls Tomar's relaxation. `OddRank` proves the comparison
between the two from first principles using the spectral library.
-/
noncomputable section
namespace TensorFrontier.OddGraph
open Polygon OAI.LinearAlgebra.MatrixExponent
variable {F : Type*} [Field F] {m d : ℕ}

theorem lower (hd : 2 ≤ d) (hm : 2 ≤ m) : target m ≤ tau F m d :=
  lower_from_formula hd hm (Rectangle.exponent_eq F (by positivity) (by norm_num) (by norm_num))

/-- Tomar §8.1. The zero value covers the constant placement. -/
def kappaValues (m : ℕ) := insert (0:ℝ)
  {r | ∃ (X : Type) (_ : MetricSpace X) (P : Seq X),
    CAT0 X ∧ Period P (2*m+1) ∧ 0 < content P (2*m+1) ∧
    r = edges P (2*m+1)/content P (2*m+1)}

def kappa (m : ℕ) := sSup (kappaValues m)

theorem kappa_bound (hm : 2 ≤ m) : target m ∈ upperBounds (kappaValues m) := by
  have hp := target_nonneg (show 1 ≤ m by omega)
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl|⟨X,inst,P,hX,h,hp',rfl⟩
  · exact hp
  exact (div_le_iff₀ hp').mpr (conjecture_10_3_metric hX h hm)

theorem kappa_upper (hm : 2 ≤ m) : kappa m ≤ target m :=
  csSup_le ⟨0,Set.mem_insert _ _⟩ (kappa_bound hm)

end TensorFrontier.OddGraph
