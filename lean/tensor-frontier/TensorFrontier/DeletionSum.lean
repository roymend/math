import TensorFrontier.DeletionBlocks

/-! # Summing over the images of the deleted rows and columns -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open Cover
variable {X Y R : Type} [Fintype X] [Fintype Y] [CommSemiring R]
  (M : X → Y → Bool) (Z : X → Y → R) (U : Finset X) (V : Finset Y)

def branch (x : ↥U ↪ X) (y : ↥V ↪ Y) :=
  middle M Z U V x y * placement (kind M U V) (dense Z U V x y) *
    placement (neighbors (Function.swap M) V U) (weights (flip Z) y x)

def partialValue (x : ↥U ↪ X) (z : Rest U ↪ X) (y : ↥V ↪ Y) :=
  middle M Z U V x y * rowPart M Z U V x y z *
    placement (neighbors (Function.swap M) V U) (weights (flip Z) y x)

theorem expand (h : RowOnly M U V) :
    orbit M (Function.uncurry Z) = ∑ x, ∑ y, branch M Z U V x y := by
  have right (x : X ↪ X) :
      (∑ y : Y ↪ Y, filled M Z x y) = ∑ y, partialValue M Z U V (first U x) (rest U x) y := by
    let a := first U x
    let w := fun (y : ↥V ↪ Y) (t : Rest V ↪ Y) =>
      middle M Z U V a y * rowPart M Z U V a y (rest U x) *
        Cover.block (flip Z) (neighbors (Function.swap M) V U) y a t
    have zero (y t) (u : ¬ apart V y t) : w y t = 0 := by
      unfold w
      rw [block_zero _ _ _ _ _ _ u,mul_zero]
    simp_rw [factors M Z U V h x]
    refine (split_sum V w zero).trans ?_
    exact sum_congr rfl fun y _ => by rw [partialValue,placement,mul_sum];rfl
  have zero (x z) (u : ¬ apart U x z) : (∑ y, partialValue M Z U V x z y) = 0 :=
    sum_eq_zero fun y _ => by rw [partialValue,row_zero _ _ _ _ _ _ _ u,mul_zero,zero_mul]
  rw [full_injections]
  simp_rw [right]
  refine (split_sum U (fun x z => ∑ y, partialValue M Z U V x z y) zero).trans ?_
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [branch,placement,mul_sum,sum_mul]
  rfl

end TensorFrontier.Hom.Inj.Saturated
