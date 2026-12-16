import TensorFrontier.PinnedInjections
import TensorFrontier.MatchingCover

/-!
# The three blocks meeting a vertex cover

After both parts of the cover are fixed, the remaining row choices
and column choices are independent. Each remaining vertex is typed
by a subset of the opposite part of the cover.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover
variable {G : Pattern} {X Y A B R : Type} [CommSemiring R]

def edge (G : Pattern) (i : G.L) (j : G.R) : Prop :=
  ∃ e, G.left e = i ∧ G.right e = j

theorem matrix_prod (h : Simple G) (f : G.L → G.R → R) :
    (∏ e, f (G.left e) (G.right e)) = ∏ i, ∏ j, if edge G i j then f i j else 1 := by
  let g := fun e => (G.left e,G.right e)
  let z (p : G.L × G.R) := if edge G p.1 p.2 then f p.1 p.2 else 1
  have sub : (∏ p ∈ univ.image g, z p) = ∏ p, z p := by
    refine prod_subset (subset_univ _) fun p _ hp => ite_eq_right ?_
    rintro ⟨e,a,b⟩
    exact hp (mem_image.mpr ⟨e,mem_univ _,Prod.ext a b⟩)
  rw [prod_image h.injOn,Fintype.prod_prod_type] at sub
  exact Eq.trans (prod_congr rfl fun e _ => (ite_eq_left
    (show edge G (G.left e) (G.right e) from ⟨e,rfl,rfl⟩)).symm) sub

variable (P : Pins G) (Z : X → Y → R)

def rowType (i : Rest P.L) : Finset ↥P.R :=
  univ.filter fun j => edge G i.val j.val
def colType (j : Rest P.R) : Finset ↥P.L :=
  univ.filter fun i => edge G i.val j.val

def center (x : ↥P.L ↪ X) (y : ↥P.R ↪ Y) :=
  ∏ i : ↥P.L, ∏ j : ↥P.R, if edge G i.val j.val then Z (x i) (y j) else 1

def weights [Fintype B] (x : A ↪ X) (y : B ↪ Y) (i : X) (D : Finset B) :=
  if i ∈ Set.range x then 0 else ∏ j, if j ∈ D then Z i (y j) else 1

def block [Fintype B] {I : Type} [Fintype I] (t : I → Finset B)
    (x : A ↪ X) (y : B ↪ Y) (z : I ↪ X) :=
  ∏ i, weights Z x y (z i) (t i)

theorem block_zero [Fintype B] {A : Type} (S : Finset A) [Fintype A]
    (t : Rest S → Finset B) (x : ↥S ↪ X) (y : B ↪ Y) (z : Rest S ↪ X)
    (e : ¬ apart S x z) : block Z t x y z = 0 := by
  obtain ⟨i,h⟩ := not_forall.mp e
  exact prod_eq_zero (mem_univ i) (ite_eq_left (not_not.mp h))

theorem factor_left (x : G.L ↪ X) (y : G.R ↪ Y) :
    block Z (rowType P) (first P.L x) (first P.R y) (rest P.L x) =
      ∏ i : Rest P.L, ∏ j : ↥P.R, if edge G i.val j.val then Z (x i.val) (y j.val) else 1 := by
  refine prod_congr rfl fun i _ => ?_
  rw [weights,ite_eq_right (split_apart P.L x i)]
  exact prod_congr rfl fun j _ => by simp [rowType];rfl

theorem factor_right (x : G.L ↪ X) (y : G.R ↪ Y) :
    block (flip Z) (colType P) (first P.R y) (first P.L x) (rest P.R y) =
      ∏ i : ↥P.L, ∏ j : Rest P.R, if edge G i.val j.val then Z (x i.val) (y j.val) else 1 := by
  rw [prod_comm (s := univ) (t := univ) (f := fun i : ↥P.L => fun j : Rest P.R =>
    if edge G i.val j.val then Z (x i.val) (y j.val) else 1)]
  refine prod_congr rfl fun j _ => ?_
  rw [weights,ite_eq_right (split_apart P.R y j)]
  exact prod_congr rfl fun i _ => by simp [colType];rfl

theorem three_blocks (h : Simple G) (x : G.L ↪ X) (y : G.R ↪ Y) :
    (∏ e, Z (x (G.left e)) (y (G.right e))) =
      center P Z (first P.L x) (first P.R y) *
      block Z (rowType P) (first P.L x) (first P.R y) (rest P.L x) *
      block (flip Z) (colType P) (first P.R y) (first P.L x) (rest P.R y) := by
  rw [factor_left,factor_right,matrix_prod h (fun i j => Z (x i) (y j))]
  have empty (i : Rest P.L) (j : Rest P.R) : ¬ edge G i.val j.val := by
    rintro ⟨e,a,b⟩
    have t := P.hit e
    rw [a,b] at t
    exact t.elim i.property j.property
  rw [split_prod P.L]
  simp_rw [split_prod P.R,prod_mul_distrib]
  simp only [empty,↓reduceIte,prod_const_one,mul_one]
  exact mul_right_comm _ _ _

end TensorFrontier.Hom.Inj.Cover
