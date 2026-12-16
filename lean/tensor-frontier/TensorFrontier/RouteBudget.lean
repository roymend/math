import TensorFrontier.PlugCost

/-!
# Averaging the error bounds after replacement

The calculation at a branch uses only the two route inequalities
and nonnegativity. Its constants are independent of the number of
vertices used to realize a line.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

variable [Fintype V] {d : V → V → ℝ} {P Q a b c : V}
  {t r z : Tri V} {f : Fin 3 → Fin 5 → ℝ}

structure Branch (d : V → V → ℝ) (t r z : Tri V) (a b c : V)
    (f : Fin 3 → Fin 5 → ℝ) : Prop where
  endline : ∀ i, Route d (t i) (r i) (f i 0)
  hub : ∀ i, Route d a (r i) (f i 1)
  mid : ∀ i, Route d (z i) (r i) (f i 2)
  left : ∀ i, Route d (z i) b (f i 3)
  right : ∀ i, Route d (z i) c (f i 4)

namespace Branch

variable (B : Branch d t r z a b c f) (h : Valid d)
include B h

theorem apex (diam : Diameter d P Q) :
    error d P Q t ≤ 2 * (∑ i, f i 0) + 6 * ∑ i, f i 1 := by
  have walk : total d t a ≤ 2 * ((∑ i, f i 0) + (∑ i, f i 1)) := by
    simpa only [total, ← mul_sum,sum_add_distrib] using
      sum_le_sum (s := univ) (fun i _ => (B.endline i).join h (B.hub i))
  have round : 3*d a (target P Q (near d P Q a)) ≤ 4 * ∑ i, f i 1 := by
    simpa [mul_sum] using sum_le_sum (s := univ) (fun i _ => (B.hub i).round h diam)
  linarith only [walk,round,h.via P Q t a]

def residue (f : Fin 3 → Fin 5 → ℝ) (i : Fin 3) := f i 3 + f i 4

theorem adjacent (i j : Fin 3) : d (z i) (z j) ≤ residue f i + residue f j := by
  unfold residue
  linarith only [(B.left i).join h (B.left j), (B.right i).join h (B.right j)]

theorem via_middle (i : Fin 3) :
    total d z (z i) ≤ (∑ j, residue f j) + residue f i := by
  rw [total,Fin.sum_univ_three,Fin.sum_univ_three]
  fin_cases i <;> simp only [h.zero,Fin.zero_eta,Fin.reduceFinMk] <;>
    linarith only [B.adjacent h 0 1,B.adjacent h 0 2,B.adjacent h 1 2,
      B.adjacent h 1 0,B.adjacent h 2 0,B.adjacent h 2 1]

theorem stretch (u : V) :
    total d t u ≤ 2 * (∑ i, f i 0) + 2 * (∑ i, f i 2) + total d z u := by
  have path (i : Fin 3) : d (t i) u ≤ 2*f i 0 + 2*f i 2 + d (z i) u := by
    linarith only [h.tri (t i) (z i) u,(B.endline i).join h (B.mid i)]
  simpa only [total,sum_add_distrib,← mul_sum] using sum_le_sum (s := univ) (fun i _ => path i)

theorem middle (diam : Diameter d P Q) :
    3*error d P Q t ≤ 6*(∑ i, f i 0) + 9*(∑ i, f i 2) +
      17/2 * (∑ i, residue f i) := by
  have localBound (i : Fin 3) :
      error d P Q t ≤ 2*(∑ j, f j 0) + 2*(∑ j, f j 2) +
        (∑ j, residue f j) + 3*f i 2 + (11/2)*residue f i := by
    have charge : 3*d (z i) (target P Q (near d P Q (z i))) ≤
        3*f i 2 + 9/2*residue f i := by
      unfold residue
      linarith only [(B.mid i).round h diam,(B.left i).round h diam,(B.right i).round h diam]
    linarith only [h.via P Q t (z i),B.stretch h (z i),B.via_middle h i,charge]
  have sum := sum_le_sum (s := univ) (fun i _ => localBound i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum] at sum
  push_cast at sum
  linarith only [sum]

theorem budget (diam : Diameter d P Q) : error d P Q t / 2 ≤ ∑ i, ∑ k, f i k := by
  have nn : 0 ≤ ∑ i, residue f i :=
    sum_nonneg (fun i _ => add_nonneg (B.left i).nonneg (B.right i).nonneg)
  have hu := B.apex h diam
  have hx := B.middle h diam
  have bound : error d P Q t / 2 ≤
      (∑ i, f i 0) + (∑ i, f i 1) + (∑ i, f i 2) + (∑ i, residue f i) := by
    linarith only [hu,hx,nn]
  simp only [residue, sum_add_distrib] at bound
  rw [sum_comm,Fin.sum_univ_five]
  linarith only [bound]

end Branch

end Girth

end TensorFrontier.Cubic
