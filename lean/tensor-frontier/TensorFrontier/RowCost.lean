import TensorFrontier.RowSymmetry

/-! # Quadratic total size, counting every input, gate and wire -/
noncomputable section
open Finset Equiv MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Counting

variable {n m : ℕ}


def symmetricBudget (n m : ℕ) := 2*n*m + 9*n^2 + 16*n + 7

namespace Interp
variable {S : Finset ℚ}
open Gate

theorem input_count (hS : S.card = n+1) (m : ℕ) (c : ℚ → ℚ) :
    ∑ g : Gate n S, (inputs m c g).card = n*m + 2*n^2 + 3*n + 1 := by
  rw [← Equiv.sum_comp encode.symm]
  simp [encode, Fintype.sum_sum_type, inputs, card_image_of_injective _ (cell_inj _),
    hS, Fintype.card_prod]
  ring

theorem child_count (hS : S.card = n+1) :
    ∑ g : Gate n S, (children g).card = 3*n^2 + 5*n + 2 := by
  rw [← Equiv.sum_comp encode.symm]
  simp [encode, Fintype.sum_sum_type, children, card_image_of_injective _ (shift_inj _),
    card_image_of_injective _ weight_inj, hS, Fintype.card_prod]
  ring

theorem wire_count (hS : S.card = n+1) (m : ℕ) (c : ℚ → ℚ) (hs : S.Nonempty) :
    (network n m hs c).wires = n*m + 5*n^2 + 8*n + 3 := by
  change ∑ g : Gate n S, ((inputs m c g).card + (children g).card) = _
  rw [sum_add_distrib,input_count hS,child_count hS]
  ring

theorem quadratic (hS : S.card = n+1) (m : ℕ) (c : ℚ → ℚ) (hs : S.Nonempty) :
    (network n m hs c).size ≤ symmetricBudget n m := by
  have lb : (network n m hs c).labels.card ≤ n*m + 2*n^2 + 3*n + 1 := by
    rw [← input_count hS m c]
    exact card_biUnion_le
  rw [Network.size, num_gates hS, wire_count hS, symmetricBudget]
  nlinarith

end Interp

end TensorFrontier.Counting
