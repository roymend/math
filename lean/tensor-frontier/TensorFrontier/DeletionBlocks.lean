import TensorFrontier.SquareInjections

/-!
# Breaking the product into independent parts after deleting a few lines

On a row-dependent remainder a row type is its pinned neighborhood
and one bit. Columns carry just their pinned neighborhoods.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open Cover
variable {X Y R : Type} [Fintype X] [Fintype Y] [CommSemiring R]
  (M : X → Y → Bool) (Z : X → Y → R) (U : Finset X) (V : Finset Y)

def neighbors (i : Rest U) : Finset ↥V := univ.filter fun j => M i.val j.val = true

def kind (i : Rest U) :=
  (neighbors M U V i,decide (∀ j : Rest V, M i.val j.val = true))

def middle (x : ↥U ↪ X) (y : ↥V ↪ Y) :=
  ∏ i : ↥U, ∏ j : ↥V, if M i.val j.val then Z (x i) (y j) else 1

def fullRow (y : ↥V ↪ Y) (i : X) (b : Bool) :=
  ∏ v, if v ∈ Set.range y then 1 else if b then Z i v else 1

def dense (x : ↥U ↪ X) (y : ↥V ↪ Y) (i : X) (t : Finset ↥V × Bool) :=
  weights Z x y i t.1 * fullRow Z V y i t.2

def rowPart (x : ↥U ↪ X) (y : ↥V ↪ Y) (z : Rest U ↪ X) :=
  ∏ i, dense Z U V x y (z i) (kind M U V i)

theorem row_zero (x : ↥U ↪ X) (y : ↥V ↪ Y) (z : Rest U ↪ X) (e : ¬ apart U x z) :
    rowPart M Z U V x y z = 0 := by
  obtain ⟨i,h⟩ := not_forall.mp e
  apply prod_eq_zero (mem_univ i)
  rw [dense,weights,ite_eq_left (not_not.mp h),zero_mul]

omit [Fintype X] in
theorem flags (h : RowOnly M U V) (i : Rest U) (j : Rest V) :
    (kind M U V i).2 = true ↔ M i.val j.val = true := by
  simp only [kind,decide_eq_true_eq]
  exact ⟨fun a => a j,fun a t => (h _ i.property _ t.property _ j.property).trans a⟩

theorem row_factor (h : RowOnly M U V) (x : X ↪ X) (y : Y ↪ Y) :
    rowPart M Z U V (first U x) (first V y) (rest U x) =
      ∏ i : Rest U, ∏ j : Y, if M i.val j then Z (x i.val) (y j) else 1 := by
  refine prod_congr rfl fun i _ => ?_
  rw [dense,weights,ite_eq_right (split_apart U x i),fullRow,
    free_product V y (fun j => if (kind M U V i).2 then Z (rest U x i) j else 1),
    split_prod V]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    simp [kind,neighbors]
    rfl
  · exact prod_congr rfl fun j _ => if_congr (flags M U V h i j) rfl rfl

omit [Fintype X] in
theorem col_factor (x : X ↪ X) (y : Y ↪ Y) :
    Cover.block (flip Z) (neighbors (Function.swap M) V U)
      (first V y) (first U x) (rest V y) =
      ∏ i : ↥U, ∏ j : Rest V, if M i.val j.val then Z (x i.val) (y j.val) else 1 := by
  rw [prod_comm (s := univ) (t := univ) (f := fun i : ↥U => fun j : Rest V =>
    if M i.val j.val then Z (x i.val) (y j.val) else 1)]
  refine prod_congr rfl fun j _ => ?_
  rw [weights,ite_eq_right (split_apart V y j)]
  refine prod_congr rfl fun i _ => ?_
  simp [neighbors,Function.swap]
  rfl

theorem factors (h : RowOnly M U V) (x : X ↪ X) (y : Y ↪ Y) :
    filled M Z x y =
      middle M Z U V (first U x) (first V y) *
      rowPart M Z U V (first U x) (first V y) (rest U x) *
      Cover.block (flip Z) (neighbors (Function.swap M) V U)
        (first V y) (first U x) (rest V y) := by
  rw [filled,split_prod U,row_factor M Z U V h,col_factor,mul_right_comm]
  congr 1
  rw [middle,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => split_prod V _

end TensorFrontier.Hom.Inj.Saturated
