import TensorFrontier.TagMatch
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Degree cannot drop at the stated volumes

In each nonempty degree class, select a constituent of maximum total
order. Its injective monomial occurs with nonzero multiplicity.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open MvPolynomial
variable {K T : Type} [Field K] {n : ℕ}
namespace Pattern

variable (P : Pattern)

abbrev Maps (n : ℕ) := (P.L → Fin n) × (P.R → Fin n)

def powers (z : P.Maps n) : (Fin n × Fin n) →₀ ℕ :=
  ∑ e, Finsupp.single (P.key z.1 z.2 e) 1

theorem powers_tally (z : P.Maps n) (q) : P.powers z q = P.tags z.1 z.2 q := by
  rw [powers,Finsupp.finsetSum_apply,tags,tally_filter,card_filter]
  simp only [Finsupp.single_apply]
  apply sum_congr rfl
  intro i _
  by_cases e : P.key z.1 z.2 i = q <;> simp [e]

theorem powers_degree (z : P.Maps n) : (P.powers z).degree = P.deg := by
  simp [powers,map_sum,deg]

def multiplicity (v : (Fin n × Fin n) →₀ ℕ) := tally (P.powers (n := n)) v

theorem coefficient (v : (Fin n × Fin n) →₀ ℕ) :
    (P.polynomial K n).coeff v = (P.multiplicity v : K) := by
  have entry (z : P.Maps n) :
      (∏ e, X (R := K) (z.1 (P.left e),z.2 (P.right e))) = monomial (P.powers z) 1 := by
    rw [powers,monomial_sum_one]
    rfl
  rw [polynomial,hom,← Fintype.sum_prod_type',coeff_sum,multiplicity,tally_filter,
    card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro z _
  rw [entry,coeff_monomial]
  split <;> simp

end Pattern

variable [Fintype T] {G : T → Pattern} {c : T → K}

theorem actual_degree [CharZero K] (hG : Reduced G) (hc : ∀ i, c i ≠ 0)
    (fit : ∀ i, (G i).l ≤ n ∧ (G i).r ≤ n) (i : T) :
    (G i).deg ≤ (source G c n).totalDegree := by
  let H := univ.filter fun j => (G j).deg = (G i).deg
  obtain ⟨j,hj,best⟩ := H.exists_max_image (fun j => (G j).l + (G j).r)
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have eq := (mem_filter.mp hj).2
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    ((fit j).1.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨y⟩ := Function.Embedding.nonempty_of_card_le
    ((fit j).2.trans_eq (Fintype.card_fin n).symm)
  let z : (G j).Maps n := (x,y)
  let v := (G j).powers z
  have deg : v.degree = (G i).deg := ((G j).powers_degree z).trans eq
  rw [← deg]
  apply MvPolynomial.le_totalDegree
  rw [mem_support_iff,source,coeff_sum]
  simp only [coeff_C_mul,Pattern.coefficient]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · have pos : 0 < (G j).multiplicity v := (tally_pos _ _).mpr ⟨z,rfl⟩
    exact mul_ne_zero (hc _) (Nat.cast_ne_zero.mpr pos.ne')
  · intro k _ ne
    have zero : (G k).multiplicity v = 0 := by
      by_contra! hn
      obtain ⟨u,hu⟩ := (tally_pos _ _).mp (Nat.pos_of_ne_zero hn)
      have same : (G j).tags z.1 z.2 = (G k).tags u.1 u.2 := by
        funext q
        rw [← Pattern.powers_tally,← Pattern.powers_tally,hu]
      have hk : k ∈ H := mem_filter.mpr ⟨mem_univ _,
        ((G k).powers_degree u).symm.trans (hu ▸ deg)⟩
      obtain ⟨l,r,h⟩ := Pattern.compare (G := G j) (H := G k)
        (x := z.1) (y := z.2) x.injective y.injective same
      have := best k hk
      exact ne (hG _ _ (h (by omega) (by omega))).symm
    simp [zero]

end TensorFrontier.Hom
