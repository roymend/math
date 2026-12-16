import TensorFrontier.CoverBlocks

/-! # Factoring the injective sum over the images of the cover -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover
variable {G : Pattern} {X Y R : Type} [Fintype X] [Fintype Y] [CommSemiring R]
  (P : Pins G) (Z : X → Y → R)

def branch (x : ↥P.L ↪ X) (y : ↥P.R ↪ Y) :=
  center P Z x y * placement (rowType P) (weights Z x y) *
    placement (colType P) (weights (flip Z) y x)

def partialValue (x : ↥P.L ↪ X) (z : Rest P.L ↪ X) (y : ↥P.R ↪ Y) :=
  center P Z x y * block Z (rowType P) x y z * placement (colType P) (weights (flip Z) y x)

theorem branches (h : Simple G) :
    evaluate G Z = ∑ x, ∑ y, branch P Z x y := by
  have right (x : G.L ↪ X) :
      (∑ y : G.R ↪ Y, ∏ e, Z (x (G.left e)) (y (G.right e))) =
      ∑ y, partialValue P Z (first P.L x) (rest P.L x) y := by
    let a := first P.L x
    let w := fun (y : ↥P.R ↪ Y) (t : Rest P.R ↪ Y) =>
      center P Z a y * block Z (rowType P) a y (rest P.L x) *
        block (flip Z) (colType P) y a t
    have zero (y t) (u : ¬ apart P.R y t) : w y t = 0 := by
      unfold w
      rw [block_zero _ _ _ _ _ _ u,mul_zero]
    simp_rw [three_blocks P Z h x]
    refine (split_sum P.R w zero).trans ?_
    exact sum_congr rfl fun y _ => by rw [partialValue,placement,mul_sum];rfl
  have zero (x z) (u : ¬ apart P.L x z) : (∑ y, partialValue P Z x z y) = 0 := by
    exact sum_eq_zero fun y _ => by
      rw [partialValue,block_zero _ _ _ _ _ _ u,mul_zero,zero_mul]
  simp_rw [evaluate,right]
  refine (split_sum P.L (fun x z => ∑ y, partialValue P Z x z y) zero).trans ?_
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [branch,placement,mul_sum,sum_mul]
  rfl

end TensorFrontier.Hom.Inj.Cover
