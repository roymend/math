import TensorFrontier.OccurrenceCopy

/-!
# Repetition preserves the optimum fraction, including repeated variables
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

namespace Bounded
variable {B n r : ℕ} (h : Nat.factorial B ∣ r) (P : Bounded B n)

def term (u : P.Key → Bool) (q : Fin n) : Bits := fun i => u (P.pos (q,i)).1
def total (u : P.Key → Bool) := ∑ q, flag (odd (P.term u q))

def assignment (a : Fin (n * 4) → Bool) (t : Slots r) (x : P.Key) :=
  a (finProdFinEquiv (P.pos.symm ⟨x,(digits h (P.degree x) t).1⟩))

def constant (u : P.Key → Bool) (z : Fin (n * 4)) :=
  u (P.pos (finProdFinEquiv.symm z)).1

theorem located (q : Fin n) (i : Four) (t : Slots r) :
    align (repeatAt (q,t),i) = ((q,i),t) := by
  change (((repeatAt.symm (repeatAt (q,t))).1,i),(repeatAt.symm (repeatAt (q,t))).2) = _
  rw [symm_apply_apply]

theorem reads_same (a : Fin (n * 4) → Bool) (t : Slots r) (q : Fin n) :
    (P.copy h).input a (repeatAt (q,t)) = P.term (P.assignment h a t) q := by
  funext i
  simp only [Form.input,copy,trans_apply,located]
  rfl

theorem collapse (u : P.Key → Bool) (t : Slots r) :
    P.assignment h (P.constant u) t = u := by
  funext x
  simp only [assignment,constant,symm_apply_apply,apply_symm_apply]

theorem sum_scores (a : Fin (n * 4) → Bool) :
    (P.copy h).satisfied a = ∑ t, P.total (P.assignment h a t) := by
  unfold Form.satisfied
  rw [← Equiv.sum_comp repeatAt (fun q => flag (odd ((P.copy h).input a q))),
    Fintype.sum_prod_type,sum_comm]
  simp only [reads_same,total]

theorem lower (u : P.Key → Bool) :
    (P.copy h).satisfied (P.constant u) = 4 * r * P.total u := by
  simp only [sum_scores,collapse,sum_const,card_univ,nsmul_eq_mul]
  simp [Slots,Four,mul_comm]

theorem sound (a : Fin (n * 4) → Bool) (c : ℝ) (lim : ∀ u, P.total u ≤ c) :
    (P.copy h).satisfied a ≤ 4*r*c := by
  rw [sum_scores]
  refine (sum_le_sum (s := univ) (fun t _ => lim (P.assignment h a t))).trans_eq ?_
  simp [Slots,Four,mul_comm]

end Bounded

end TensorFrontier.Cubic.Parity
