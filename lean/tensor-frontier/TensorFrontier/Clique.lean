import TensorFrontier.Components
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Parameterized clique and its homogeneous components

Bläser and Engels, *Parameterized Valiant's classes*, full version
(arXiv:1907.12287v2), Example 4.4. The edge variable space is padded
by unused coordinates on and below the diagonal.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Clique
variable {F : Type} [Field F] {n k d q : ℕ}
  {S T : Finset (Fin n)} {i j : Fin n}

abbrev Var (n : ℕ) := Fin n ⊕ Fin n × Fin n

def pairs (S : Finset (Fin n)) := S.offDiag.filter (fun z => z.1 < z.2)

theorem mem_pairs {z : Fin n × Fin n} :
    z ∈ pairs S ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ z.1 < z.2 := by
  simp only [pairs,mem_filter,mem_offDiag]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2.1,h.2.2.ne⟩,h.2.2⟩⟩

theorem pair_count (S : Finset (Fin n)) :
    (pairs S).card = S.card.choose 2 := by
  let P (z : Fin n × Fin n) := z.1 < z.2
  have flip (z : Fin n × Fin n) : z.swap ∈ S.offDiag.filter (fun p => ¬ P p) ↔
      z ∈ pairs S := by
    simp only [mem_filter,mem_offDiag,mem_pairs,Prod.fst_swap,Prod.snd_swap,P]
    constructor
    · rintro ⟨⟨a,b,ne⟩,l⟩
      exact ⟨b,a,lt_of_le_of_ne (le_of_not_gt l) ne.symm⟩
    · rintro ⟨a,b,l⟩
      exact ⟨⟨b,a,l.ne.symm⟩,l.not_gt⟩
  have eq : (pairs S).card = (S.offDiag.filter (fun p => ¬ P p)).card := by
    refine card_bij (fun a _ => a.swap) (fun a h => (flip _).mpr h)
      (fun _ _ _ _ h => Prod.swap_injective h) ?_
    intro z hz
    exact ⟨z.swap,(flip _).mp (by simpa using hz),Prod.swap_swap z⟩
  have h := card_filter_add_card_filter_not (s := S.offDiag) P
  rw [← eq,offDiag_card] at h
  rw [Nat.choose_two_right,Nat.mul_sub_one]
  change (pairs S).card + (pairs S).card = _ at h
  omega

def deg (k : ℕ) := k + k.choose 2

theorem deg_inj : Function.Injective deg := by
  have inc : StrictMono deg := fun a b h => Nat.add_lt_add_of_lt_of_le h
    (Nat.choose_le_choose _ h.le)
  exact inc.injective

theorem deg_le (le : k ≤ n) : deg k ≤ n+n*n := by
  unfold deg
  exact Nat.add_le_add le ((Nat.choose_le_choose 2 le).trans
    ((Nat.choose_le_pow ..).trans_eq (pow_two n)))

def term (F : Type) [Field F] (S : Finset (Fin n)) : MvPolynomial (Var n) F :=
  (∏ i ∈ S, X (.inl i)) * ∏ z ∈ pairs S, X (.inr z)

def weighted (k : ℕ) (w : Finset (Fin n) → F) :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, C (w S) * term F S

def poly (F : Type) [Field F] (n k : ℕ) := weighted k (fun _ : Finset (Fin n) => (1:F))

theorem homogeneous_term (F : Type) [Field F] (S : Finset (Fin n)) :
    (term F S).IsHomogeneous (deg S.card) := by
  have l := IsHomogeneous.prod S (fun i => X (.inl i : Var n)) (fun _ => 1)
    (fun _ _ => isHomogeneous_X F _)
  have r := IsHomogeneous.prod (pairs S) (fun z => X (.inr z : Var n)) (fun _ => 1)
    (fun _ _ => isHomogeneous_X F _)
  simpa [term,deg,pair_count] using l.mul r

theorem homogeneous (w : Finset (Fin n) → F) (k : ℕ) :
    (weighted k w).IsHomogeneous (deg k) := by
  apply IsHomogeneous.sum
  intro S h
  simpa only [zero_add,(mem_powersetCard.mp h).2] using
    (isHomogeneous_C _ (w S)).mul (homogeneous_term F S)

theorem sum_eq (F : Type) [Field F] (n k : ℕ) :
    poly F n k = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, term F S := by
  simp [poly,weighted]

theorem zero (F : Type) [Field F] (h : n < k) : poly F n k = 0 := by
  rw [sum_eq]
  apply sum_eq_zero
  intro S hs
  have b := card_le_univ S
  rw [(mem_powersetCard.mp hs).2,Fintype.card_fin] at b
  exact (h.not_ge b).elim

def allSizes (F : Type) [Field F] (n : ℕ) :=
  ∑ k ∈ range (n+1), poly F n k

theorem by_degree (F : Type) [Field F] (n k : ℕ) :
    homogeneousComponent (deg k) (allSizes F n) = poly F n k := by
  have h (j) : homogeneousComponent (deg k) (poly F n j) =
      if k=j then poly F n j else 0 := by
    unfold poly
    rw [homogeneousComponent_of_mem (n := deg j) (homogeneous _ _)]
    simp only [deg_inj.eq_iff]
  rw [allSizes,map_sum]
  simp only [h,sum_ite_eq,mem_range,Nat.lt_succ_iff]
  split
  · rfl
  · next l => exact (zero F (lt_of_not_ge l)).symm

theorem all_degree (F : Type) [Field F] (n : ℕ) : (allSizes F n).totalDegree ≤ n+n*n := by
  apply totalDegree_finsetSum_le
  intro j hj
  exact (homogeneous _ _).totalDegree_le.trans (deg_le (Nat.le_of_lt_succ (mem_range.mp hj)))

end TensorFrontier.Clique
