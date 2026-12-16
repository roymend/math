import TensorFrontier.Collect
import TensorFrontier.RowProfile

/-! # Counting maps of the column side and protecting one coefficient -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Moments
namespace Column

variable {T L : Type} [Fintype T] [Field L] {m D k b : ℕ}
    {G : T → Pattern} {c : T → L}

abbrev Label (G : T → Pattern) (m : ℕ) := Σ i : T, (G i).R → Fin m

def high (G : T → Pattern) (m b : ℕ) : Finset (Label G m) :=
  (univ.filter fun i => b ≤ (G i).l).sigma fun _ => univ

theorem high_iff (x : Label G m) : x ∈ high G m b ↔ b ≤ (G x.1).l := by
  simp [high]

theorem count_high (hm : 0 < m) (bound : ∀ i, b ≤ (G i).l → (G i).r ≤ k) :
    (high G m b).card ≤ Fintype.card T * m^k := by
  rw [high,card_sigma]
  let B := univ.filter fun i => b ≤ (G i).l
  calc
    _ ≤ ∑ _i ∈ B, m^k := by
      apply sum_le_sum
      intro i hi
      rw [card_univ,Fintype.card_fun,Fintype.card_fin]
      exact Nat.pow_le_pow_right hm (bound i (mem_filter.mp hi).2)
    _ = B.card * m^k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)

def exponent (hD : ∀ i, (G i).deg ≤ D) (x : Label G m) :=
  (G x.1).profile (hD x.1) x.2

def weight (G : T → Pattern) (c : T → L) (x : Label G m) : L := c x.1

omit [Fintype T] in
theorem degree (hD : ∀ i, (G i).deg ≤ D) (x : Label G m) :
    length (exponent hD x) = (G x.1).l := Pattern.profile_length _ _ _

theorem protected_coeff [CharZero L] (hG : Reduced G) (hc : ∀ i, c i ≠ 0)
    (hD : ∀ i, (G i).deg ≤ D)
    (hx : ∃ i, b ≤ (G i).l) (bound : ∀ i, b ≤ (G i).l → (G i).r ≤ m) :
    ∃ x ∈ high G m b, combined (high G m b) (exponent hD) (weight G c) (exponent hD x) ≠ 0 := by
  let S := univ.filter fun i => b ≤ (G i).l
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,maximal⟩ := S.exists_max_image (fun j => (G j).r) hS
  have hi' := (mem_filter.mp hi).2
  let y := (Fintype.equivFin (G i).R).toEmbedding.trans (Fin.castLEEmb (bound i hi'))
  let x : Label G m := ⟨i,y⟩
  have hx' : x ∈ high G m b := (high_iff x).mpr hi'
  refine ⟨x,hx',single_source (hc i) ⟨x,hx',rfl⟩ ?_⟩
  intro z hz eq
  have hz' : z.1 ∈ S := mem_filter.mpr ⟨mem_univ _,(high_iff z).mp hz⟩
  have hmatch := (G i).profile_match (hD i) (H := G z.1) (h' := hD z.1) (z := z.2)
    y.injective eq.symm
  exact congrArg c (hG i z.1 (hmatch.2.2 (maximal z.1 hz'))).symm

theorem regroup (hD : ∀ i, (G i).deg ≤ D) (c : T → L) (x : Fin m → L) :
    combination G c (Pattern.rowTest D x) =
      value (univ : Finset (Label G m)) (exponent hD) (weight G c)
        (fun j => moment x (vectorOrders m D j)) := by
  rw [combination,value,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [(G i).profile_sum (hD i),mul_sum]
  rfl

end Column
end TensorFrontier.Hom
