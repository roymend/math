import TensorFrontier.QuerySound

/-!
# Projections satisfying an edge pass in 999 out of 1000 trials
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X Y : Type} [Fintype X] [Fintype Y]

def coordinate {Z : Type} (i : Z) : Table Z := fun z => z i

theorem one_error (j : X) :
    (𝔼 w : X → Trial, spin (errors w j)) = damp := by
  let s : Cube X := fun i => decide (j = i)
  have h : active s = {j} := by ext i; simp [active,s,eq_comm]
  have e (w : X → Trial) : walsh s (errors w) = spin (errors w j) := by
    rw [walsh,← Fintype.prod_ite_eq j (fun i => spin (errors w i))]
    simp [s,factor]
  simpa only [e,h,card_singleton,pow_one] using average_noise s

private theorem cancel (x y z w : Bool) : spin x * spin y * spin z *
    spin (xor true (xor x (xor y (xor z w)))) = -spin w := by
  cases x <;> cases y <;> cases z <;> cases w <;> norm_num [spin]

theorem query_complete (π : X → Y) (j : X) :
    rate π (coordinate (π j)) (coordinate j) = 999 / 1000 := by
  have e (q : Coins X Y) :
      product π (coordinate (π j)) (coordinate j) q = -spin (errors q.2.2.2 j) :=
    cancel _ _ _ _
  have h := rate_eq π (coordinate (π j)) (coordinate j)
  simp_rw [e, average_pair,Fintype.expect_const] at h
  have z : (𝔼 w : X → Trial, -spin (errors w j)) = -damp := by
    rw [Fintype.expect_eq_sum_div_card,sum_neg_distrib,neg_div,
      ← Fintype.expect_eq_sum_div_card,one_error]
  rw [z,damp] at h
  linarith only [h]

end TensorFrontier.Cubic.Parity.Projection
