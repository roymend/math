import TensorFrontier.Quadratic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Selecting exactly one occurrence of each color

Expand a product of affine factors. Alternating over the disabled
colors kills every subset that misses a color. Extracting the degree
equal to the number of colors then gives a bijection. The elements
marked none cannot occur in such a subset.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open MvPolynomial
variable {E J σ F : Type} [Fintype E] [Fintype J] [Field F]
variable (tag : E → Option J) (S : Finset E)

def covers := ∀ j : J, ∃ e ∈ S, tag e = some j
def colorful := S.card = Fintype.card J ∧ covers tag S
def unused := univ.filter fun j : J => ¬ ∃ e ∈ S, tag e = some j
def enabled (W : Finset J) (a : Option J) := ∀ j ∈ W, a ≠ some j

omit [Fintype E] in
theorem unused_empty : unused tag S = ∅ ↔ covers tag S := by
  simp [Finset.eq_empty_iff_forall_notMem,unused,covers]

omit [Fintype E] in
theorem enabled_iff (W : Finset J) : (∀ e ∈ S, enabled W (tag e)) ↔ W ⊆ unused tag S := by
  constructor
  · intro h j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨e,he,k⟩
    exact h e he j hj k
  intro h e he j hj k
  exact (mem_filter.mp (h hj)).2 ⟨e,he,k⟩

theorem sieve (F : Type) [Field F] :
    (∑ W : Finset J, if ∀ e ∈ S, enabled W (tag e) then (-1:F)^W.card else 0) =
      if covers tag S then 1 else 0 := by
  have h : (univ.filter fun W : Finset J => ∀ e ∈ S, enabled W (tag e)) =
      (unused tag S).powerset := by
    ext W
    simp only [mem_filter,mem_univ,true_and,mem_powerset,enabled_iff]
  rw [← sum_filter,h]
  have k := prod_one_add (f := fun _ : J => (-1:F)) (unused tag S)
  simp only [prod_const] at k
  rw [← k,← unused_empty]
  by_cases e : unused tag S = ∅
  · simp [e]
  · simp [e,Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr e)]

def part (v : E → MvPolynomial σ F) (W : Finset J) (u : F) (e : E) :=
  if enabled W (tag e) then C u * v e else 0

def product (v : E → MvPolynomial σ F) (W : Finset J) (u : F) :=
  ∏ e, (1 + part tag v W u e)

omit [Fintype J] in
theorem part_prod (v : E → MvPolynomial σ F) (W : Finset J) (u : F) :
    (∏ e ∈ S, part tag v W u e) =
      C (u^S.card) * (if ∀ e ∈ S, enabled W (tag e) then ∏ e ∈ S, v e else 0) := by
  split
  next h =>
    rw [map_pow,← prod_const (s := S),← prod_mul_distrib]
    exact prod_congr rfl fun e he => by simp [part,h e he]
  next h =>
    rw [mul_zero]
    push Not at h
    obtain ⟨e,he,k⟩ := h
    exact prod_eq_zero he (by simp [part,k])

theorem univ_powerset (E : Type) [Fintype E] :
    (univ : Finset E).powerset = univ := by ext; simp

theorem degree_select (v : E → MvPolynomial σ F) (W : Finset J)
    (D : Finset F) (a : F → F)
    (h : ∀ r < Fintype.card E + 1, ∑ t ∈ D, a t * t^r =
      if r = Fintype.card J then 1 else 0) :
    (∑ u ∈ D, C (a u) * product tag v W u) =
      ∑ S : Finset E, if S.card = Fintype.card J then
        if ∀ e ∈ S, enabled W (tag e) then ∏ e ∈ S, v e else 0 else 0 := by
  simp only [product,prod_one_add,univ_powerset,part_prod]
  exact sample_sum D a _ _ h (fun S : Finset E => if ∀ e ∈ S, enabled W (tag e) then
    ∏ e ∈ S, v e else 0) Finset.card (fun S => Nat.lt_succ_of_le (card_le_univ S))

theorem color_select (v : E → MvPolynomial σ F)
    (D : Finset F) (a : F → F)
    (h : ∀ r < Fintype.card E + 1, ∑ t ∈ D, a t * t^r =
      if r = Fintype.card J then 1 else 0) :
    (∑ W : Finset J, C ((-1:F)^W.card) * ∑ u ∈ D, C (a u) * product tag v W u) =
      ∑ S : Finset E, if colorful tag S then ∏ e ∈ S, v e else 0 := by
  simp_rw [degree_select tag v _ D a h]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  by_cases he : S.card = Fintype.card J
  · simp only [he,↓reduceIte,colorful,true_and]
    have d (W : Finset J) : C ((-1:F)^W.card) *
        (if ∀ e ∈ S, enabled W (tag e) then ∏ e ∈ S, v e else 0) =
        C (if ∀ e ∈ S, enabled W (tag e) then (-1:F)^W.card else 0) *
          ∏ e ∈ S, v e := by split <;> simp
    simp_rw [d]
    rw [← sum_mul,← map_sum,sieve]
    split <;> simp
  · simp [colorful,he]

end TensorFrontier.Hom.Inj
