import PrimeBounds.Markers
import PrimeBounds.DisjointLegs
/-!
# Charging mixed coefficients of precomputed weights

A quotient contributes the pair consisting of the output and divisor.
To use the quotient itself as a factor we recurse on a strictly smaller mask.
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {J L : Type} {d : ℕ}

variable [LinearOrder J] [Fintype I]
variable (φ : RF K I →+* F) (D : J → L → L → I → F)
variable [Fintype J] (W : Submodule F (Row J L → F))

def Pays (s : Finset J) (x : RF K I) : Prop :=
  2 ≤ s.card → ∀ z : Row J L → F, Uses (feet s)ᶜ z → z * marked φ D s x ∈ W

def PaysPair (x y : RF K I) : Prop :=
  ∀ (i j : J), i ≠ j → ∀ z : Row J L → F, Uses (feet {i,j})ᶜ z →
    z * marked φ D {i} x * marked φ D {j} y ∈ W

variable {φ D W} {x y : RF K I}

/-- Either recur on a factor or meet the two chosen markers. -/
theorem pay_term (h : PaysPair φ D W x y) {s t : Finset J} (hs : 2 ≤ s.card) (ht : t ⊆ s)
    (hx : Pays φ D W t x) (hy : Pays φ D W (s \ t) y)
    {z : Row J L → F} (hz : Uses (feet s)ᶜ z) :
    z * (marked φ D t x * marked φ D (s \ t) y) ∈ W := by
  by_cases he : 2 ≤ t.card
  · rw [mul_comm (marked φ D t x),← mul_assoc]
    exact hx he _ ((pullback hz ht).mul (away_left (marked_uses φ D _ _)))
  by_cases hf : 2 ≤ (s \ t).card
  · rw [← mul_assoc]
    exact hy hf _ ((pullback hz Finset.sdiff_subset).mul (away_right (marked_uses φ D _ _) s))
  obtain ⟨i,j,ne,hi,hj,eq⟩ := two_marks ht hs he hf
  rw [hj,hi,← mul_assoc]
  exact h i j ne z (eq ▸ hz)

theorem pay_quotient (h : PaysPair φ D W (x/y) y) (hn : y ≠ 0)
    (hx : ∀ s, Pays φ D W s x) (hy : ∀ s, Pays φ D W s y)
    (s : Finset J) : Pays φ D W s (x/y) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs z hz
    have hu := hx s hs z hz
    have he := marked_mul φ D s (x/y) y
    rw [div_mul_cancel₀ _ hn] at he
    rw [he,← Finset.add_sum_erase _ _ (Finset.mem_powerset_self s),mul_add,Finset.mul_sum] at hu
    have ht : ∑ t ∈ s.powerset.erase s,
        z * (marked φ D t (x/y) * marked φ D (s \ t) y) ∈ W := by
      refine W.sum_mem fun t m => ?_
      obtain ⟨ne,hsub⟩ := Finset.mem_erase.mp m
      have sub := Finset.mem_powerset.mp hsub
      exact pay_term h hs sub (ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)) (hy _) hz
    have hm := W.sub_mem hu ht
    rw [add_sub_cancel_right,Finset.sdiff_self,marked_empty] at hm
    have hh : φ y • (z * marked φ D s (x/y)) ∈ W := by
      convert hm using 1
      funext r
      simp [mul_comm,mul_assoc]
    have hp := (map_ne_zero_iff φ φ.injective).mpr hn
    simpa only [smul_smul,inv_mul_cancel₀ hp,one_smul] using W.smul_mem (φ y)⁻¹ hh

theorem preprocess {G : Finset (RF K I × RF K I)} {U : Set (RF K I)}
    (r : Recipes (still K I) (start K I) U G)
    (h : ∀ x y, (x,y) ∈ G → PaysPair φ D W x y) :
    ∀ x ∈ U, ∀ s, Pays φ D W s x := by
  apply r (fun x => ∀ s, Pays φ D W s x)
  · intro x hx s hs z _
    rw [marked_start φ D hs hx,mul_zero]
    exact W.zero_mem
  · intro a ha x y hx hy s hs z hz
    rw [marked_lin φ D ha,mul_add,mul_smul_comm]
    exact W.add_mem (hx _ hs z hz) (W.smul_mem _ (hy _ hs z hz))
  · intro x y m hx hy s hs z hz
    rw [marked_mul,Finset.mul_sum]
    exact W.sum_mem fun t ht => pay_term (h _ _ m) hs (Finset.mem_powerset.mp ht) (hx _) (hy _) hz
  · intro x y m hn hx hy
    exact pay_quotient (h _ _ m) hn hx hy

end Solve
end Circuit
end PrimeBounds
