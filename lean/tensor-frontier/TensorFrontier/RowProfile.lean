import TensorFrontier.Encode
import TensorFrontier.TagMatch
import TensorFrontier.MomentSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Turning a bipartite homomorphism sum into products of moments -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Moments
namespace Pattern
variable (G : Pattern) {m D : ℕ} (h : G.deg ≤ D)

def vectorIndex (h : G.deg ≤ D) (y : G.R → Fin m) (i : G.L) : Vectors m D :=
  ⟨fun j => ⟨G.vector y i j,Nat.lt_succ_of_le ((tally_le _ _).trans h)⟩,G.vector_ne y i⟩

def profile (h : G.deg ≤ D) (y : G.R → Fin m) := tally (G.vectorIndex h y)

theorem profile_length (y : G.R → Fin m) : length (G.profile h y) = G.l :=
  tally_total _

theorem profile_match {H : Pattern} {h' : H.deg ≤ D} {y : G.R → Fin m} {z : H.R → Fin m}
    (hy : Function.Injective y) (eq : G.profile h y = H.profile h' z) :
    G.l = H.l ∧ G.r ≤ H.r ∧ (H.r ≤ G.r → G.Iso H) := by
  obtain ⟨e,he⟩ := match_tally eq
  refine ⟨Fintype.card_congr e,G.compare_rows (y' := z) hy e ?_⟩
  intro i
  funext j
  exact congrArg (fun w : Vectors m D => (w.val j).val) (he i)

variable {L : Type} [Field L]

def rowTest (D : ℕ) (x : Fin m → L) (i j : Fin m) := x i ^ ((D+1)^j.val)

theorem row_term (x : Fin m → L) (z : G.L → Fin m) (y : G.R → Fin m) :
    (∏ e, rowTest D x (z (G.left e)) (y (G.right e))) =
    ∏ i, x (z i) ^ (vectorOrders m D (G.vectorIndex h y i)) := by
  let f (p : G.L × Fin m) := rowTest D x (z p.1) p.2
  change (∏ e, f (G.key id y e)) = _
  rw [prod_tally,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  change (∏ j : Fin m, (x (z i) ^ ((D+1)^j.val)) ^ (G.vector y i j)) =
    (x (z i)) ^ (∑ j : Fin m, G.vector y i j * (D+1)^j.val)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact prod_congr rfl (fun j _ => by rw [← pow_mul,Nat.mul_comm])

theorem profile_sum (x : Fin m → L) :
    G.hom (rowTest D x) = ∑ y : G.R → Fin m,
      term (G.profile h y) (fun j => moment x (vectorOrders m D j)) := by
  rw [hom,sum_comm]
  apply sum_congr rfl
  intro y _
  rw [term,profile,← prod_tally]
  change _ = ∏ i, ∑ t : Fin m, x t ^ vectorOrders m D (G.vectorIndex h y i)
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun z _ => G.row_term h x z y

end Pattern
end TensorFrontier.Hom
