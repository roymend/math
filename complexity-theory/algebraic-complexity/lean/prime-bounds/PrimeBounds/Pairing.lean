import PrimeBounds.Extract
import PrimeBounds.TiltBound

/-! # Ordered and correction tensors from a quartic pairing -/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Circuit
variable {F V A : Type} [Field F] [AddCommGroup V] [Module F V]

open Twist
namespace Quartic
variable {B : Type} [Fintype B] (Q : Quartic F V B)


def ordered (x x' y z : V) := ∑ i, ∑ j, Q.w i j * (Q.b i x y * Q.b j x' z)
def corr (x x' y z : V) := ∑ i, ∑ j, Q.w i j * ((Q.l i x * Q.r i x') * Q.b j y z)

def main (X Y Z : A → V) (u : Four A) : F :=
  Q.ordered (X u.1) (X u.2.1) (Y u.2.2.1) (Z u.2.2.2)
def extra (X Y Z : A → V) (u : Three A) : F :=
  Q.corr (X u.1) (X u.1) (Y u.2.1) (Z u.2.2)

def firstForm (i : B × Bool) : V →ₗ[F] F := if i.2 then Q.l i.1 else Q.r i.1
def otherForm (i : B × Bool) : V →ₗ[F] F := if i.2 then Q.r i.1 else Q.l i.1

def lists (X Y Z : A → V) : Lists (B × Bool) (Q.main X Y Z) where
  l i x := Q.firstForm i (X x)
  f i y := Q.otherForm i (Y y)
  k i w := Q.firstForm i (X w)
  g i z := Q.otherForm i (Z z)
  d i j := Q.w i.1 j.1
  eqn x w y z := by
    simp only [main,ordered,Fintype.sum_prod_type,Fintype.sum_bool,firstForm,otherForm,
      Bool.false_eq_true,ite_false,ite_true,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold b cross
    ring

def weight (j : B) (x x' : V) : F := ∑ i, Q.w i j * (Q.l i x * Q.r i x')

theorem regroup (x x' y z : V) :
    Q.corr x x' y z = ∑ j : B × Bool, Q.weight j.1 x x' * Q.firstForm j y * Q.otherForm j z := by
  rw [corr,Finset.sum_comm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool,firstForm,otherForm,Bool.false_eq_true,ite_false,ite_true,
    weight,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  unfold b cross
  ring

def labels (X Y Z : A → V) : Labels (B × Bool) (Q.extra X Y Z) where
  a j x := Q.weight j.1 (X x) (X x)
  b j y := Q.firstForm j (Y y)
  c j z := Q.otherForm j (Z z)
  eqn x y z := Q.regroup (X x) (X x) (Y y) (Z z)

theorem eval_eq {r : F} (hr : r^2-r ≠ 0) (x y z : V) :
    extract r Q.eval x y z = Q.ordered x x y z + Q.corr x x y z :=
  extract_eval Q hr x y z

theorem polar_eq {r : F} (hr : r^2-r ≠ 0) (x w y z : V)
    (h : extract r Q.eval (x+w) y z = extract r Q.eval x y z + extract r Q.eval w y z) :
    Q.ordered x w y z + Q.ordered w x y z = -(Q.corr x w y z + Q.corr w x y z) := by
  have e : Q.ordered (x+w) (x+w) y z =
      Q.ordered x x y z + Q.ordered w w y z + (Q.ordered x w y z + Q.ordered w x y z) := by
    simp only [ordered,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    simp only [b,cross,map_add]
    ring
  have f : Q.corr (x+w) (x+w) y z =
      Q.corr x x y z + Q.corr w w y z + (Q.corr x w y z + Q.corr w x y z) := by
    simp only [corr,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    simp only [map_add]
    ring
  rw [Q.eval_eq hr,Q.eval_eq hr,Q.eval_eq hr,e,f] at h
  linear_combination h

def polarLabels (X Y Z : A → V) {r : F} (hr : r^2-r ≠ 0)
    (h : ∀ i j y z, extract r Q.eval (X i + X j) (Y y) (Z z) =
      extract r Q.eval (X i) (Y y) (Z z) + extract r Q.eval (X j) (Y y) (Z z)) :
    PolarLabels (B × Bool) (Q.main X Y Z) where
  a j x w := -(Q.weight j.1 (X x) (X w) + Q.weight j.1 (X w) (X x))
  b j y := Q.firstForm j (Y y)
  c j z := Q.otherForm j (Z z)
  eqn x w y z := by
    change Q.ordered (X x) (X w) (Y y) (Z z) + Q.ordered (X w) (X x) (Y y) (Z z) = _
    rw [Q.polar_eq hr _ _ _ _ (h x w y z),Q.regroup,Q.regroup]
    simp only [neg_mul,add_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib]

end Quartic
end Circuit
end PrimeBounds
