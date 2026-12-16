import TensorFrontier.ProjectedLabel

/-!
# Local bound for the accepting probability
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X Y : Type} [Fintype X] [Fintype Y]

def rate (π : X → Y) (a : Table Y) (b : Table X) :=
  𝔼 q, flag (odd (answer π a b q))

theorem rate_eq (π : X → Y) (a : Table Y) (b : Table X) :
    2 * rate π a b = 1 - 𝔼 q, product π a b q := by
  rw [rate,mul_expect]
  simp_rw [sign_value]
  rw [Fintype.expect_eq_sum_div_card,sum_sub_distrib,Fintype.expect_eq_sum_div_card]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,sub_div,div_self (by positivity)]

theorem combination (π : X → Y) (b : Table X) (l : Weight Y) :
    matchValue π (mixture b spread) l =
    ∑ t, coeff b t ^ 2 * matchValue π (spread t) l := by
  simp only [matchValue,mixture,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem query_bound [Nonempty Y] (π : X → Y) (a : Table Y) (b : Table X) :
    2 * rate π a b ≤ 1 + 500 * matchValue π (mixture b spread) (decoded a) := by
  rw [rate_eq,bias,sub_eq_add_neg,← sum_neg_distrib,combination,mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun t _ => charged _ _ _ _)

end TensorFrontier.Cubic.Parity.Projection
