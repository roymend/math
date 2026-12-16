import TensorFrontier.TableNoise
import TensorFrontier.WalshTable

/-!
# Four Boolean queries associated to a projection
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X Y : Type}

abbrev Coins (X Y : Type) := Cube Y × Cube Y × Cube X × (X → Trial)

def lastQuery (π : X → Y) (x y : Cube Y) (z : Cube X) (w : X → Trial) : Cube X :=
  fun i => xor true (xor (x (π i)) (xor (y (π i)) (xor (z i) (errors w i))))

theorem last_twice (π : X → Y) (x y : Cube Y) (z : Cube X) (w : X → Trial) :
    lastQuery π x y (lastQuery π x y z w) w = z := by
  funext i
  unfold lastQuery
  cases x (π i) <;> cases y (π i) <;> cases z i <;> cases errors w i <;> rfl

def answer (π : X → Y) (a : Table Y) (b : Table X) (q : Coins X Y) : Bits :=
  let (x,y,z,w) := q
  vec (a x) (a y) (b z) (b (lastQuery π x y z w))

def product (π : X → Y) (a : Table Y) (b : Table X) (q : Coins X Y) : ℝ :=
  let (x,y,z,w) := q
  spin (a x) * spin (a y) * spin (b z) * spin (b (lastQuery π x y z w))

private theorem eval_odd (i j k l : Bool) :
    2 * flag (odd (vec i j k l)) = 1 - spin i * spin j * spin k * spin l := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [flag,odd,vec,spin]

theorem sign_value (π : X → Y) (a : Table Y) (b : Table X) (q : Coins X Y) :
    2 * flag (odd (answer π a b q)) = 1 - product π a b q :=
  eval_odd _ _ _ _

variable [Fintype X] [Fintype Y]

theorem last_factor (π : X → Y) (t : Cube X) (x y : Cube Y) (z : Cube X) (w : X → Trial) :
    walsh t (lastQuery π x y z w) =
      walsh t (fun _ => true) * walsh (project π t) x * walsh (project π t) y *
        walsh t z * walsh t (errors w) := by
  rw [project_char,project_char]
  simp only [walsh,lastQuery,factor_xor,prod_mul_distrib,Function.comp_apply,mul_assoc]

end TensorFrontier.Cubic.Parity.Projection
