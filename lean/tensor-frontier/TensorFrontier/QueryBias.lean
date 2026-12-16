import TensorFrontier.ParityQueries

/-!
# Fourier expansion of the four-query bias

Expand only the fourth query. The three remaining averages are
Fourier coefficients, two of them equal, and the fourth average
gives the effect of the independent noise.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X Y : Type} [Fintype X] [Fintype Y]

def portion (π : X → Y) (a : Table Y) (b : Table X) (t : Cube X) (q : Coins X Y) : ℝ :=
  let (x,y,z,w) := q
  coeff b t * walsh t (fun _ => true) *
    ((spin (a x) * walsh (project π t) x) *
      ((spin (a y) * walsh (project π t) y) *
        ((spin (b z) * walsh t z) * walsh t (errors w))))

theorem portion_sum (π : X → Y) (a : Table Y) (b : Table X) (q : Coins X Y) :
    ∑ t, portion π a b t q = product π a b q := by
  obtain ⟨x,y,z,w⟩ := q
  unfold product
  dsimp only
  rw [← inversion b (lastQuery π x y z w),mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [last_factor]
  unfold portion
  dsimp only
  ring

def contribution (π : X → Y) (a : Table Y) (b : Table X) (t : Cube X) : ℝ :=
  coeff b t ^ 2 * (coeff a (project π t) ^ 2 *
    (walsh t (fun _ => true) * damp ^ (active t).card))

theorem portion_average (π : X → Y) (a : Table Y) (b : Table X) (t : Cube X) :
    (𝔼 q, portion π a b t q) = contribution π a b t := by
  unfold portion
  dsimp only
  rw [← mul_expect, average_both (fun x => spin (a x) * walsh (project π t) x)
    (fun p : Cube Y × Cube X × (X → Trial) => (spin (a p.1) * walsh (project π t) p.1) *
      ((spin (b p.2.1) * walsh t p.2.1) * walsh t (errors p.2.2)))]
  rw [average_both (fun y => spin (a y) * walsh (project π t) y)
    (fun p : Cube X × (X → Trial) => (spin (b p.1) * walsh t p.1) * walsh t (errors p.2))]
  rw [average_both (fun z => spin (b z) * walsh t z) (fun w => walsh t (errors w)),
    average_noise]
  unfold contribution coeff
  ring

theorem bias (π : X → Y) (a : Table Y) (b : Table X) :
    (𝔼 q, product π a b q) = ∑ t, contribution π a b t := by
  simp_rw [← portion_sum,expect_sum_comm,portion_average]

end TensorFrontier.Cubic.Parity.Projection
