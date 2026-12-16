import TensorFrontier.BooleanOrbit
import TensorFrontier.ColorProduct
import TensorFrontier.BalancedEntries

/-!
# Extraction using only scalar samples and affine forms

All four mask tests and all disabled colors are evaluated on the
original matrix dimensions. No matrix reciprocals are needed.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial
variable {X Y σ F : Type} [Fintype X] [Fintype Y] [Field F]
  {M : X → Y → Bool} {k q : ℕ} (A : Side M k q) (B : Side (Function.swap M) k q)
  (o : Fin k) (T : Table k q σ F)

def tag (z : X × Y) := some (tint A B o z)

def input (W : Finset (Pair k)) (u : F) (z : X × Y) :=
  1 + part (tag A B o) (balanced A B o T) W u z

def output := (contrast A B : MvPolynomial σ F) ^ Sq k *
  ∑ a, ∑ b, C (count A B a b : F) * target T a b

def present (N : X → Y → Bool) (z : X × Y) :=
  if N z.1 z.2 then balanced A B o T z else 0

theorem term_input (N : X → Y → Bool) (W : Finset (Pair k)) (u : F) :
    term N (input A B o T W u) = product (tag A B o) (present A B o T N) W u := by
  refine prod_congr rfl fun z _ => ?_
  unfold input part present
  split_ifs <;> simp

variable (D : Finset F) (c : F → F)
  (hc : ∀ r < cells X Y + 1, ∑ u ∈ D, c u * u^r = if r = Sq k then 1 else 0)

set_option maxHeartbeats 520000 in
include hc in
theorem extract_one {p : Shuffle X Y} (pin : Pins A B (permuted M p)) :
    (∑ W : Finset (Pair k), C ((-1:F)^W.card) * ∑ u ∈ D, C (c u) *
      term (permuted M p) (input A B o T W u)) =
    (contrast A B : MvPolynomial σ F) ^ Sq k * allBlocks A B (permuted M p) T := by
  simp only [term_input]
  rw [color_select _ _ D c hc]
  change (∑ S : Finset (X × Y), if colorful (fun e => some (tint A B o e)) S then
    ∏ e ∈ S, present A B o T (permuted M p) e else 0) = _
  rw [← expand_colors]
  trans ∏ z : Pair k, (contrast A B : MvPolynomial σ F) * block A B (permuted M p) T z.1 z.2
  · refine prod_congr rfl fun ⟨i,j⟩ _ => ?_
    exact (paired A B o T (permuted M p) i j).trans (difference_eq A B T pin i j)
  rw [prod_mul_distrib,prod_const,card_univ]
  rfl

include hc in
theorem extract :
    output A B T = ∑ W : Finset (Pair k), C ((-1:F)^W.card) * ∑ u ∈ D, C (c u) *
      restricted M (masks A B) (input A B o T W u) := by
  unfold output
  rw [← collect A B T o,mul_sum]
  let f (W : Finset (Pair k)) (u : F) (p : Shuffle X Y) :=
    C ((-1:F)^W.card) * (C (c u) * term (permuted M p) (input A B o T W u))
  have e (W : Finset (Pair k)) :
      C ((-1:F)^W.card) * ∑ u ∈ D, C (c u) * restricted M (masks A B) (input A B o T W u) =
        ∑ p ∈ selected M (masks A B), ∑ u ∈ D, f W u p := by
    simp only [f,restricted,mul_sum]
    rw [sum_comm]
  simp only [e]
  rw [sum_comm (s := (univ : Finset (Finset (Pair k))))]
  refine sum_congr rfl fun p hp => ?_
  have pin := ((chosen_iff A B _).mp (mem_filter.mp hp).2).1
  simpa only [f,mul_sum] using (extract_one A B o T D c hc (p := p) pin).symm

end TensorFrontier.Hom.Inj.Saturated
