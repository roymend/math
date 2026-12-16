import PrimeBounds.Quartic

/-! # Exact extraction of the repeated, first, first multidegree -/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Circuit
variable {F V A : Type} [Field F] [AddCommGroup V] [Module F V]


def cut (f : V → F) (x y z : V) : F :=
  f (x+y+z) - f (x+y) - f (x+z) + f x - (f (y+z) - f y - f z + f 0)

def extract (r : F) (f : V → F) (x y z : V) : F :=
  (cut f (r • x) y z - r * cut f x y z) / (r^2 - r)

theorem extract_sum [Fintype A] (r : F) (f : A → V → F) (x y z : V) :
    extract r (fun w => ∑ a, f a w) x y z = ∑ a, extract r (f a) x y z := by
  simp only [extract,cut,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum,
    Finset.sum_div]

theorem extract_scale (r a : F) (f : V → F) (x y z : V) :
    extract r (fun w => a * f w) x y z = a * extract r f x y z := by
  unfold extract cut
  ring

def cross (l m : V →ₗ[F] F) (x y : V) := l x * m y + m x * l y

set_option maxHeartbeats 2000000 in
theorem cut_four (l m u v : V →ₗ[F] F) (x y z : V) :
    cut (fun w => (l w * m w) * (u w * v w)) x y z =
      l x * m x * cross u v y z + cross l m y z * (u x * v x) +
      cross l m x y * cross u v x z + cross l m x z * cross u v x y +
      (l y * m y * cross u v x z + cross l m x z * (u y * v y) +
       l z * m z * cross u v x y + cross l m x y * (u z * v z) +
       cross l m y z * (cross u v x y + cross u v x z) +
       (cross l m x y + cross l m x z) * cross u v y z) := by
  simp only [cut,cross,map_add,map_zero]
  ring

theorem cross_scale (r : F) (l m : V →ₗ[F] F) (x y : V) :
    cross l m (r • x) y = r * cross l m x y := by
  simp only [cross,map_smul,smul_eq_mul]
  ring

theorem extract_four {r : F} (hr : r^2 - r ≠ 0) (l m u v : V →ₗ[F] F) (x y z : V) :
    extract r (fun w => (l w * m w) * (u w * v w)) x y z =
      l x * m x * cross u v y z + cross l m y z * (u x * v x) +
      cross l m x y * cross u v x z + cross l m x z * cross u v x y := by
  rw [extract,div_eq_iff hr,cut_four,cut_four]
  simp only [map_smul,smul_eq_mul,cross_scale]
  ring

variable [Fintype A] (Q : Quartic F V A)

def Quartic.b (i : A) (x y : V) := cross (Q.l i) (Q.r i) x y
def Quartic.q (i : A) (x : V) := Q.l i x * Q.r i x
def Quartic.w (i j : A) := Q.d i j + Q.d j i

theorem extract_eval {r : F} (hr : r^2 - r ≠ 0) (x y z : V) :
    extract r Q.eval x y z =
      (∑ i, ∑ j, Q.w i j * (Q.b i x y * Q.b j x z)) +
        ∑ i, ∑ j, Q.w i j * (Q.q i x * Q.b j y z) := by
  have he (u : V) : Q.eval u = ∑ i, ∑ j, Q.d i j * (Q.q i u * Q.q j u) := by
    simp only [Quartic.eval,Quartic.q,mul_assoc]
  have e (i j : A) :
      extract r (fun w => Q.d i j * (Q.q i w * Q.q j w)) x y z =
      Q.d i j * ((Q.q i x * Q.b j y z + Q.b i x y * Q.b j x z)) +
      Q.d i j * ((Q.q j x * Q.b i y z + Q.b j x y * Q.b i x z)) := by
    rw [extract_scale r _ (fun w => Q.q i w * Q.q j w)]
    unfold Quartic.q Quartic.b
    rw [extract_four hr]
    ring
  rw [funext he, extract_sum r (fun i w => ∑ j, Q.d i j * (Q.q i w * Q.q j w))]
  simp_rw [extract_sum r (fun j w => Q.d _ j * (Q.q _ w * Q.q j w)),e]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j =>
    Q.d i j * (Q.q j x * Q.b i y z + Q.b j x y * Q.b i x z))]
  simp only [Quartic.w,add_mul,mul_add,Finset.sum_add_distrib]
  ring

end Circuit
end PrimeBounds
