import TensorFrontier.OrbitGrowth
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# One map hitting every bucket on every large set

For a family of subsets of a q-element alphabet of size at least
Q times the number of buckets, a single assignment to buckets works
for all members provided the number of tests is less than 2^Q.
The proof counts failed assignments using natural numbers only.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k n q Q T B L r m : ℕ}

theorem binomial_two (a n : ℕ) : a^(n+1) + (n+1)*a^n ≤ (a+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+1)]
    apply le_trans _ (Nat.mul_le_mul_right (a+1) ih)
    ring_nf
    omega

theorem avoid_block (T : ℕ) (h : 0 < T) : 2*(T-1)^T ≤ T^T := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  change 2*a^(a+1) ≤ (a+1)^(a+1)
  apply le_trans _ (binomial_two a a)
  rw [pow_succ]
  nlinarith [Nat.zero_le (a^a)]

theorem avoid_many (hT : 0 < T) (hm : Q*T ≤ m) :
    2^Q * (T-1)^m ≤ T^m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,pow_add,← mul_assoc,mul_comm Q T,pow_mul,pow_mul,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (avoid_block T hT) _)
    (Nat.pow_le_pow_left (Nat.sub_le ..) _)

def avoid (S : Finset (Fin q)) (i : Fin T) : Finset (Fin q → Fin T) :=
  Fintype.piFinset (fun x => if x ∈ S then univ.erase i else univ)

theorem avoid_le (S : Finset (Fin q)) (i : Fin T) (big : Q*T ≤ S.card) :
    2^Q * (avoid S i).card ≤ T^q := by
  have eq : (avoid S i).card = (T-1)^S.card * T^(q-S.card) := by
    rw [avoid,Fintype.card_piFinset]
    simp only [apply_ite Finset.card,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
    rw [prod_ite]
    have comp : (univ.filter fun x => x ∉ S) = Sᶜ := by ext;simp
    have pos : (univ.filter fun x => x ∈ S) = S := by ext;simp
    rw [comp,pos,prod_const,prod_const,card_compl,Fintype.card_fin]
  rw [eq,← mul_assoc]
  apply (Nat.mul_le_mul_right _ (avoid_many (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))
    big)).trans
  rw [← pow_add,Nat.add_sub_of_le (by simpa using card_le_univ S)]

theorem buckets {Y : Type} (A : Finset Y) (S : Y → Finset (Fin q)) (hT : 0 < T)
    (big : ∀ y ∈ A, Q*T ≤ (S y).card) (few : A.card*T < 2^Q) :
    ∃ f : Fin q → Fin T, ∀ y ∈ A, ∀ i, ∃ x ∈ S y, f x = i := by
  let tests := A ×ˢ (univ : Finset (Fin T))
  let bad := tests.biUnion (fun z => avoid (S z.1) z.2)
  have small : bad.card < (univ : Finset (Fin q → Fin T)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    apply (Nat.mul_lt_mul_left (by positivity : 0 < 2^Q)).mp
    calc
      _ ≤ 2^Q * ∑ z ∈ tests, (avoid (S z.1) z.2).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _ ∈ tests, T^q := by
        rw [mul_sum]
        exact sum_le_sum fun z hz => avoid_le _ _ (big _ (mem_product.mp hz).1)
      _ = A.card*T * T^q := by simp [tests]
      _ < _ := Nat.mul_lt_mul_of_pos_right few (by positivity)
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨f,fun y hy i => ?_⟩
  by_contra! no
  apply hf
  apply mem_biUnion.mpr
  refine ⟨(y,i),mem_product.mpr ⟨hy,mem_univ _⟩,Fintype.mem_piFinset.mpr ?_⟩
  intro x
  by_cases hx : x ∈ S y
  · simpa [hx] using no x hx
  · simp [hx]

theorem large_enough (k L : ℕ) : ∃ N, ∀ Q : ℕ, N ≤ Q →
    L+2 ≤ Q ∧ Q^((k+1)*(L+1)) < 2^Q := by
  obtain ⟨N,h⟩ := Hom.Sym.budget ((k+1)*(L+1)) 0
  refine ⟨N+L+2,fun Q hQ => ⟨by omega,?_⟩⟩
  obtain ⟨j,b,c⟩ := h Q (by omega)
  simp only [zero_add,one_mul] at b
  exact c.trans_le ((Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) (by omega)))


end TensorFrontier.Robust
