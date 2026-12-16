import TensorFrontier.ContrastFilter
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Polynomial cost of projecting a saturated orbit sum -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial
variable {X Y σ F : Type} [Fintype X] [Fintype Y] [Field F]
  {M : X → Y → Bool} {k q : ℕ} (A : Side M k q) (B : Side (Function.swap M) k q)
  (o : Fin k) (T : Table k q σ F)

theorem small_entry (h : ∀ i j, (T i j).totalDegree ≤ 2) (z : X × Y) :
    (balanced A B o T z).totalDegree ≤ 2 := by
  have b (x y i j) : (pulse x y z (T i j)).totalDegree ≤ 2 := by
    unfold pulse
    split
    · exact h i j
    simp
  have d {s t : MvPolynomial σ F} (l : s.totalDegree ≤ 2) (r : t.totalDegree ≤ 2) :
      (s-t).totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le l r)
  unfold balanced response
  apply (totalDegree_finsetSum _ _).trans
  refine Finset.sup_le fun u _ => (totalDegree_finsetSum _ _).trans ?_
  exact Finset.sup_le fun v _ => d (d (b ..) (b ..)) (d (b ..) (b ..))

theorem small_input (h : ∀ i j, (T i j).totalDegree ≤ 2)
    (W : Finset (Pair k)) (u : F) (z : X × Y) :
    (input A B o T W u z).totalDegree ≤ 2 := by
  unfold input part
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) ?_
  split
  · exact (totalDegree_mul _ _).trans (by simpa using small_entry A B o T h z)
  simp

variable [Infinite F]

theorem project_masks (M : X → Y → Bool) (L : List (Mask X Y))
    (Z : X × Y → MvPolynomial σ F) (h : ∀ z, (Z z).totalDegree ≤ 2) :
    Quadratic ((cells X Y+1)^L.length) (polynomial M F) (restricted M L Z) := by
  induction L generalizing Z with
  | nil =>
    rw [initial,List.length_nil,pow_zero,← specialize]
    exact Quadratic.singleton _ h
  | cons D L ih =>
    obtain ⟨S,c,b,e⟩ := samples (F := F) (cells X Y+1) (score D M)
    refine Quadratic.combine (N := (cells X Y+1)^L.length) S c
      (fun t => restricted M L (dye D t Z)) (fun t _ => ih _ ?_) (step M D L S c e Z) ?_
    · intro z
      unfold dye
      exact (totalDegree_mul _ _).trans (by simpa using h z)
    rw [b,List.length_cons,pow_succ']

def cost (k b : ℕ) := Fintype.card (Finset (Pair k)) * ((b+1) * (b+1)^4)

include o in
theorem project (h : ∀ i j, (T i j).totalDegree ≤ 2) :
    Quadratic (cost k (cells X Y)) (polynomial M F) (output A B T) := by
  obtain ⟨D,c,b,e⟩ := samples (F := F) (cells X Y+1) (Sq k)
  refine Quadratic.combine (N := (cells X Y+1) * (cells X Y+1)^4)
    univ (fun W : Finset (Pair k) => (-1:F)^W.card)
    (fun W => ∑ u ∈ D, C (c u) * restricted M (masks A B) (input A B o T W u))
    (fun W _ => ?_) (extract A B o T D c e) (by rw [card_univ];exact le_rfl)
  refine Quadratic.combine (N := (cells X Y+1)^4) D c
    (fun u => restricted M (masks A B) (input A B o T W u))
    (fun u _ => project_masks M (masks A B) _ (small_input A B o T h W u)) rfl ?_
  rw [b]

end TensorFrontier.Hom.Inj.Saturated
