import TensorFrontier.MixedWords

/-!
# Orbit sums for Boolean matrices

Both parts have full host order. Isolated vertices remain in the
matrix. Every permutation is counted, including those that yield
the same monomial. A normalization can be applied afterwards.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial
variable {X Y σ R : Type} [Fintype X] [Fintype Y] [CommSemiring R]
  (M : X → Y → Bool)

def term (Z : X × Y → R) := ∏ z, if M z.1 z.2 then Z z else 1

def restricted (L : List (Mask X Y)) (Z : X × Y → R) :=
  ∑ p ∈ selected M L, term (permuted M p) Z

def orbit (Z : X × Y → R) := ∑ p : Shuffle X Y, term (permuted M p) Z

theorem initial (Z : X × Y → R) : restricted M [] Z = orbit M Z := by
  simp [restricted,selected,Chosen,orbit]

def polynomial (F : Type) [Field F] : MvPolynomial (X × Y) F := orbit M MvPolynomial.X

variable {F : Type} [Field F]

theorem specialize (Z : X × Y → MvPolynomial σ F) :
    aeval Z (polynomial M F) = orbit M Z := by
  simp [polynomial,orbit,term,apply_ite (aeval Z)]

def dye (D : Mask X Y) (t : F) (Z : X × Y → MvPolynomial σ F) (z : X × Y) :=
  C (if z ∈ D then t else 1) * Z z

theorem term_dye (D : Mask X Y) (t : F) (Z : X × Y → MvPolynomial σ F) :
    term M (dye D t Z) = C (t ^ score D M) * term M Z := by
  have e (z : X × Y) : (if M z.1 z.2 then dye D t Z z else 1) =
      C (if z ∈ D ∧ M z.1 z.2 = true then t else 1) *
        (if M z.1 z.2 then Z z else 1) := by
    simp only [dye]
    split_ifs <;> simp_all
  have g : univ.filter (fun z : X × Y => z ∈ D ∧ M z.1 z.2 = true) =
      D.filter (fun z => M z.1 z.2 = true) := by
    ext z
    simp
  simp only [term,e,prod_mul_distrib,← map_prod,← prod_filter,g,prod_const,score]

def cells (X Y : Type) [Fintype X] [Fintype Y] := Fintype.card (X × Y)

theorem step (D : Mask X Y) (L : List (Mask X Y))
    (S : Finset F) (c : F → F)
    (h : ∀ r < cells X Y + 1, ∑ t ∈ S, c t * t^r = if r = score D M then 1 else 0)
    (Z : X × Y → MvPolynomial σ F) :
    restricted M (D::L) Z = ∑ t ∈ S, C (c t) * restricted M L (dye D t Z) := by
  have b : selected M (D::L) =
      (selected M L).filter (fun p => score D (permuted M p) = score D M) := by
    ext p
    simp only [selected,mem_filter,mem_univ,true_and]
    simp [Chosen,and_comm]
  unfold restricted
  rw [b,sum_filter]
  simp only [term_dye,mul_sum,← mul_assoc,← map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have lt : score D (permuted M p) < cells X Y + 1 :=
    Nat.lt_succ_of_le (card_le_univ _)
  rw [← sum_mul,← map_sum,h _ lt]
  split <;> simp

end TensorFrontier.Hom.Inj.Saturated
