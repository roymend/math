import TensorFrontier.CoverLogic
import TensorFrontier.MatchingWidth
import TensorFrontier.SubgraphFamily

/-!
# Counting width dichotomy for injective polynomials

The gap on each side only has to go to infinity with host size.
The bound is uniform over the rational entries of the host matrices.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Family

variable {I : Type} {P : Family I} {a : I → ℚ}

def Logical (P : Family I) (a : I → ℚ) :=
  ∃ d, ∀ i, Counting.WidthLE d
    (fun X : Counting.Table (P.n i) (P.m i) => a i * evaluate (P.G i) X)

theorem Bounded.logical (h : P.Bounded) (a : I → ℚ) : P.Logical a := by
  obtain ⟨k,b⟩ := h
  refine ⟨2*k+1,fun i => ?_⟩
  obtain ⟨q,l,r⟩ := Cover.pins (b i)
  exact Cover.width q (P.simple i) (by omega) (a i)

theorem logic (gap : P.Growing) (ha : ∀ i, a i ≠ 0) :
    P.Logical a ↔ P.Bounded := by
  refine ⟨?_,fun h => h.logical a⟩
  rintro ⟨d,w⟩
  let k := d+2
  obtain ⟨H,h⟩ := gap (k^3 * 2^k)
  apply P.small_exceptions (H := H) (k := k^2)
  intro i size matching
  have t := h i size
  have room := P.room i
  exact counting_lower (by omega : d+1 < k) matching
    ((Nat.add_le_add_left t _).trans room.1) ((Nat.add_le_add_left t _).trans room.2)
    _ (ha i) (w i)

end TensorFrontier.Hom.Inj.Family
