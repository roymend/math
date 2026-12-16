import TensorFrontier.PortPieces

/-!
# Exact accounting when contact sets are joined
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

namespace Piece
variable {C D I J X Y : Type}
variable (A : Piece C I) (B : Piece D J)
  (e : X × C ≃ Y × D)
variable [Fintype X] [Fintype C] [Fintype I] [Fintype Y] [Fintype D] [Fintype J]
variable (l : X → C ⊕ I → Bool) (r : Y → D ⊕ J → Bool)

def pins (q : X × C) := l q.1 (.inl q.2)

theorem price :
    (sewn A B e).graph.value (paint l r) =
      (∑ x, A.score (l x)) + (∑ y, B.score (r y)) +
        ∑ z : X × C, bit (pins l z) (pins r (e z)) := by
  have rev : (∑ y, ∑ d, bit (r y (.inl d)) (pins l (e.symm (y,d)))) =
      ∑ x, ∑ c, bit (l x (.inl c)) (pins r (e (x,c))) := by
    have h := Equiv.sum_comp e (fun z => bit (pins r z) (pins l (e.symm z)))
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    simp only [symm_apply_apply] at h
    simpa only [pins] using h.symm.trans (by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      exact fun c _ => swap_bit _ _ :
      (∑ x, ∑ c, bit (pins r (e (x,c))) (pins l (x,c))) =
        ∑ x, ∑ c, bit (pins l (x,c)) (pins r (e (x,c))))
  unfold pins at rev ⊢
  rw [Band.price]
  simp only [sewn,score,Fintype.sum_sum_type,Fintype.sum_prod_type,
    sumCongr_apply,prodCongr_apply,Sum.map_inl,Sum.map_inr,Prod.map_apply,refl_apply,
    paint,bridge,sum_add_distrib,div_eq_mul_inv,← sum_mul,rev]
  ring

end Piece

end TensorFrontier.Cubic.Parity
