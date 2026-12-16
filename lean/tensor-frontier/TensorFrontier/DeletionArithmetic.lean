import TensorFrontier.DeletionFormula
import TensorFrontier.DeletionLogic
import TensorFrontier.SaturatedLower

/-!
# Arithmetic consequences of bounded and large deletion number

Bounded deletion gives formulas regardless of the number of types.
For bounded type count, a positive power of the host size along a
subsequence rules out polynomial-size border circuits in characteristic
zero. Growth slower than every power is not covered by this obstruction.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open Cover OAI.Computability.VPVNP PolynomiallyBounded MvPolynomial

theorem budget_poly (k : ℕ) : PolynomiallyBounded (budget k) := by
  have t (r : ℕ) (f : ℕ → ℕ) (h : PolynomiallyBounded f) :
      PolynomiallyBounded (fun n => typeCost n r (f n)) := by
    have g := ((const (r+1)).mul ((h.add (const 1)).add (const 1))).add (const 1)
    exact (succ.pow (r+1)).mul (((PolynomiallyBounded.id.mul g).add (const 1)).add (const 1))
  have r : PolynomiallyBounded (rowCost k) :=
    ((const (k*2)).add (PolynomiallyBounded.id.mul (const 2))).add (const 1)
  have e := t (2^k*2) _ r
  have f := t (2^k) _ (const (k*2))
  have w := ((((const (k*(k*2+1))).add e).add (const 1)).add f).add (const 1)
  have b (z : ℕ → ℕ) (h : PolynomiallyBounded z) :=
    (succ.pow k).mul (h.add (const 1))
  exact (const 2).add ((const 3).mul ((b _ (b _ w)).add (const 1)))

namespace Series
variable {I F : Type} [Field F] (P : Series I) (c : I → F)

def Exact (m : Model) :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ i, m.computes (s (P.size i)) (P.poly c i)

def Border (m : Model) :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ i, m.border (degree (P.matrix i)) (s (P.size i)) (P.poly c i)

def Large := ∃ p : ℕ, ∀ H, ∃ i g, H ≤ g ∧ H ≤ P.size i ∧
    P.size i ≤ g^p ∧ ¬ Thin (P.matrix i) g

variable {P c} {m : Model}

theorem Deletions.exact [Infinite F] (h : P.Deletions) (c : I → F) (m : Model) :
    P.Exact c m := by
  obtain ⟨k,b⟩ := h
  refine ⟨_,budget_poly k,fun i => ?_⟩
  simpa only [Fintype.card_fin,size,poly] using upper _ (b i) (c i) m

theorem Exact.border (h : P.Exact c m) : P.Border c m := by
  obtain ⟨s,p,h⟩ := h
  exact ⟨s,p,fun i => (h i).border _⟩

theorem Border.circuit (h : P.Border c m) : P.Border c .circuit := by
  obtain ⟨s,p,h⟩ := h
  have t := (const 2).add ((const 3).mul (Model.sim_poly (PolynomiallyBounded.id.pow 2) p))
  refine ⟨_,t,fun i => (h i).circuit.mono ?_⟩
  have le : Fintype.card (Fin (P.n i) × Fin (P.m i)) ≤ (P.size i)^2 := by
    simp only [Fintype.card_prod,Fintype.card_fin,size,pow_two]
    exact Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)
  unfold Model.simBound
  gcongr

theorem hard [CharZero F] (flats : Flats F) (m : Model) (few : P.FewTypes) (wide : P.Large)
    (hc : ∀ i, c i ≠ 0) : ¬P.Exact c m ∧ ¬P.Border c m := by
  have neg : ¬P.Border c m := by
    intro easy
    obtain ⟨s,sp,t⟩ := easy.circuit
    obtain ⟨b,L,le⟩ := absorb sp
    obtain ⟨D,e⟩ := few
    obtain ⟨p,h⟩ := wide
    obtain ⟨H,high⟩ := lower flats D p 1 b
    obtain ⟨i,g,hg,hi,u,v⟩ := h (H+L)
    apply high _ (by omega : H ≤ g) _ _ _ _ (hc i) (e i) u v
    rw [one_mul]
    exact (t i).mono (le _ (by omega))
  exact ⟨fun h => neg h.border,neg⟩

end Series

end TensorFrontier.Hom.Inj.Saturated
