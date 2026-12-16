import TensorFrontier.SubgraphFamily
import TensorFrontier.CoverFormula
import TensorFrontier.MatchingLower

/-!
# Characterization by bounded matching number

In characteristic zero, for families with power-law slack, bounded
matching number is equivalent to polynomial size in each of the three
ordinary arithmetic models, also at the border of the degree component.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj
open OAI.Computability.VPVNP PolynomiallyBounded MvPolynomial

theorem Cover.budget_poly (k : ℕ) : PolynomiallyBounded (budget k) := by
  have t (r s : ℕ) : PolynomiallyBounded (fun n => typeCost n r s) :=
    (succ.pow (r+1)).mul (((PolynomiallyBounded.id.mul
      (const ((r+1)*(s+1+1)+1))).add (const 1)).add (const 1))
  have f := t (2^k) (k*2)
  have w := ((((const (k*(k*2+1))).add f).add (const 1)).add f).add (const 1)
  have b (z : ℕ → ℕ) (h : PolynomiallyBounded z) :=
    (succ.pow k).mul (h.add (const 1))
  exact (const 2).add ((const 3).mul ((b _ (b _ w)).add (const 1)))

namespace Family
variable {I F : Type} [Field F] {P : Family I} {M : Model} {c : I → F}

def polynomial (P : Family I) (c : I → F) (i : I) :=
  C (c i) * poly (P.G i) F (P.n i) (P.m i)

def Exact (P : Family I) (c : I → F) (M : Model) :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ i, M.computes (s (P.size i)) (P.polynomial c i)

def Border (P : Family I) (c : I → F) (M : Model) :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ i, M.border (P.G i).deg (s (P.size i)) (P.polynomial c i)

theorem Bounded.exact [Infinite F] (h : P.Bounded) (c : I → F) (M : Model) :
    P.Exact c M := by
  obtain ⟨k,b⟩ := h
  exact ⟨_,Cover.budget_poly k,fun i => Cover.upper (P.simple i) (b i) (c i) (P.n i) (P.m i) M⟩

theorem Exact.border (h : P.Exact c M) : P.Border c M := by
  obtain ⟨s,p,h⟩ := h
  exact ⟨s,p,fun i => (h i).border _⟩

theorem Border.circuit (h : P.Border c M) : P.Border c .circuit := by
  obtain ⟨s,p,h⟩ := h
  have t := (const 2).add ((const 3).mul (Model.sim_poly (PolynomiallyBounded.id.pow 2) p))
  refine ⟨_,t,fun i => (h i).circuit.mono ?_⟩
  have le : Fintype.card (Fin (P.n i) × Fin (P.m i)) ≤ (P.size i)^2 := by
    simp only [Fintype.card_prod,Fintype.card_fin,size,pow_two]
    exact Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)
  unfold Model.simBound
  gcongr

theorem classification [CharZero F] (flats : Flats F) (M : Model) (gap : P.PowerGap)
    (hc : ∀ i, c i ≠ 0) : (P.Exact c M ↔ P.Bounded) ∧ (P.Border c M ↔ P.Bounded) := by
  have hard (easy : P.Border c M) : P.Bounded := by
    obtain ⟨s,sp,t⟩ := easy.circuit
    obtain ⟨b,L,le⟩ := absorb sp
    obtain ⟨p,H,h⟩ := gap
    obtain ⟨K,N,high⟩ := simple_lower flats p 1 b
    apply P.small_exceptions (H := H+L+N^p+1) (k := K)
    intro i hi matching
    have size := h i (by omega)
    have n : N ≤ P.gap i := by
      by_contra! lt
      have := size.trans (Nat.pow_le_pow_left lt.le p)
      omega
    apply high _ n _ _ _ _ (hc i) (P.simple i) (P.room i).1 (P.room i).2 size matching
    rw [one_mul]
    exact (t i).mono (le _ (by omega))
  exact ⟨⟨fun h => hard h.border,fun b => b.exact c M⟩,hard,fun b => (b.exact c M).border⟩

end Family

end TensorFrontier.Hom.Inj
