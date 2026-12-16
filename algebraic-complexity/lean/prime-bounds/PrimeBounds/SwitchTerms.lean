import PrimeBounds.Lists

/-! # Three implementations on the exterior wire -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}

namespace Twist

variable {R : Type} [Fintype R] [Nonempty R] [Fintype A]


variable {U : Four A → K} (P : SpectralPlacementPrices K X)

def pathCost (A : Type) [Fintype A] (y q z : X) : ℝ :=
  dist y q * fee (Finset A) + dist q z * fee (Finset A)

theorem first_bound (H : Lists R U) (p q y z : X) :
    h₆ P (first U) p q y z ≤ P.diagonal {p,y,z} * fee R + pathCost A y q z := by
  have : Nonempty X := ⟨p⟩
  rw [pathCost, add_comm (dist y q * _)]
  apply (table₆ P (first U) p q y z).bound ((tripleCost P p y z R).pair
    ((wireCost P q z (Finset A)).pair (wireCost P y q (Finset A))))
    (k:=fun x i => H.l i.1 x.1.1 * (H.f i.1 x.1.2.2.1 * ind x.2.1 i.2.2) *
      L x.1.2.1 i.2.2 i.2.1 *
      (∑ j, H.tail i.1 j x.1.2.2.2 * D j i.2.1 x.2.2))
  · refine Factors.mul (Factors.mul (Factors.mul (site p ?_) (site y ?_))
      (site q ?_)) (site z ?_)
    · intro a b i j h e
      dsimp only
      rw [h.1.1 rfl,e.1.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.1.2.2.1 rfl,h.2.1 rfl,e.1.2.1 rfl,e.2.2.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.1.2.1 rfl,e.2.2.2 rfl,e.2.1.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.1.2.2.2 rfl,h.2.2 rfl,e.1.2.2 rfl,e.2.1.2 rfl]
  · rintro ⟨⟨k,i,y,z⟩,h,o⟩
    simp only [first,H.collect,LD,Fintype.sum_prod_type,one_mul,ind,mul_ite,mul_one,
      mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intros
    ring

theorem second_bound (H : Lists R U) (p q y z : X) :
    h₆ P (second U) p q y z ≤ P.diagonal {p,y,z} * fee R + pathCost A y q z := by
  have : Nonempty X := ⟨p⟩
  apply (table₆ P (second U) p q y z).bound ((tripleCost P p y z R).pair
    ((wireCost P y q (Finset A)).pair (wireCost P q z (Finset A))))
    (k:=fun x i => H.rev.l i.1 x.1.1 * (H.rev.f i.1 x.1.2.2.2 * ind x.2.2 i.2.2) *
      L x.1.2.1 i.2.1 i.2.2 *
      (∑ j, H.rev.tail i.1 j x.1.2.2.1 * D j x.2.1 i.2.1))
  · refine Factors.mul (Factors.mul (Factors.mul (site p ?_) (site z ?_))
      (site q ?_)) (site y ?_)
    · intro a b i j h e
      dsimp only
      rw [h.1.1 rfl,e.1.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.1.2.2.2 rfl,h.2.2 rfl,e.1.2.2 rfl,e.2.2.2 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.1.2.1 rfl,e.2.1.2 rfl,e.2.2.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.1.2.2.1 rfl,h.2.1 rfl,e.1.2.1 rfl,e.2.1.1 rfl]
  · rintro ⟨⟨k,i,y,z⟩,h,o⟩
    have er (j : A) : U (j,k,y,z) = rev U (k,j,z,y) := rfl
    simp only [second,er,H.rev.collect,DL,Fintype.sum_prod_type,one_mul,ind,mul_ite,mul_one,
      mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intros
    ring

theorem repair_bound (U : Four A → K) (p q y z : X) :
    h₆ P (repair U) p q y z ≤ h₄ P U p q y z + pathCost A y q z := by
  have : Nonempty X := ⟨p⟩
  apply (table₆ P (repair U) p q y z).bound ((table₄ P U p q y z).supply.pair
    ((wireCost P y q (Finset A)).pair (wireCost P q z (Finset A))))
    (k:=fun x i => ind x.1.1 i.1.1 * (ind x.1.2.2.1 i.1.2.2.1 * ind x.2.1 i.2.1) *
      DL x.1.2.1 i.1.2.1 i.2.1 i.2.2 * (ind x.1.2.2.2 i.1.2.2.2 * ind x.2.2 i.2.2))
  · refine Factors.mul (Factors.mul (Factors.mul (site p ?_) (site y ?_))
      (site q ?_)) (site z ?_)
    · intro a b i j h e
      dsimp only
      rw [h.1.1 rfl,e.1.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.1.2.2.1 rfl,h.2.1 rfl,e.1.2.2.1 rfl,e.2.1.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.1.2.1 rfl,e.1.2.1 rfl,e.2.1.2 rfl,e.2.2.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.1.2.2.2 rfl,h.2.2 rfl,e.1.2.2.2 rfl,e.2.2.2 rfl]
  · rintro ⟨⟨k,i,y,z⟩,h,o⟩
    simp [repair,Fintype.sum_prod_type,ind,ite_mul,mul_ite]

end Twist
end PrimeBounds
