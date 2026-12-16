import TensorFrontier.DiameterRound
import Mathlib.Tactic.FinCases

/-!
# A common endpoint for three terminals

Instead of introducing probability spaces, we average pointwise
bounds with their exact rational weights. All sums below have only
three terms. The coefficient 17/18 will be used for the last edges.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} [Fintype V] [Fintype W] {d : V → V → ℝ} {u v x y z P Q : V}
open Valid
abbrev Tri (V : Type) := Fin 3 → V

def total (d : V → V → ℝ) (t : Tri V) (z : V) := ∑ i, d (t i) z
def choose (d : V → V → ℝ) (P Q : V) (t : Tri V) := decide (total d t P ≤ total d t Q)
def error (d : V → V → ℝ) (P Q : V) (t : Tri V) := total d t (target P Q (choose d P Q t))

variable {r t X : Tri V} {a b c : V}

omit [Fintype V] in
theorem minimal (d : V → V → ℝ) (P Q : V) (t : Tri V) (s : Bool) :
    error d P Q t ≤ total d t (target P Q s) := by
  unfold error target choose
  cases s <;> by_cases e : total d t P ≤ total d t Q <;> simp [e,le_of_not_ge]

namespace Valid

theorem via (h : Valid d) (P Q : V) (t : Tri V) (u : V) :
    error d P Q t ≤ total d t u + 3 * d u (target P Q (near d P Q u)) := by
  apply (minimal _ _ _ _ (near d P Q u)).trans
  simpa [total,sum_add_distrib] using sum_le_sum (s := univ)
    (fun i _ => h.tri (t i) u (target P Q (near d P Q u)))

theorem stretch (h : Valid d) (t r X : Tri V) (u : V) :
    total d t u ≤ 2 * (∑ i, defect d (t i) (r i)) +
      2 * (∑ i, defect d (X i) (r i)) + total d X u := by
  have path (i : Fin 3) : d (t i) u ≤
      2*defect d (t i) (r i) + 2*defect d (X i) (r i) + d (X i) u := by
    linarith only [h.tri (t i) (X i) u,h.even (t i) (r i) (X i)]
  simpa [total,sum_add_distrib,mul_sum] using sum_le_sum (s := univ) (fun i _ => path i)

theorem apex (h : Valid d) (diam : Diameter d P Q) (t r : Tri V) (a : V) :
    error d P Q t ≤ 2 * (∑ i, defect d (t i) (r i)) + 6 * ∑ i, defect d a (r i) := by
  have walk : total d t a ≤
      2 * (∑ i, defect d (t i) (r i)) + 2 * (∑ i, defect d a (r i)) := by
    simpa [total,sum_add_distrib,mul_sum,mul_add] using
      sum_le_sum (s := univ) (fun i _ => h.even (t i) (r i) a)
  have round : 3*d a (target P Q (near d P Q a)) ≤ 4 * ∑ i, defect d a (r i) := by
    simpa [mul_sum] using sum_le_sum (s := univ) (fun i _ => h.rounding diam a (r i))
  linarith only [walk,round,h.via P Q t a]

def residue (d : V → V → ℝ) (X : Tri V) (b c : V) (i : Fin 3) :=
  defect d (X i) b + defect d (X i) c

theorem via_pair (h : Valid d) (X : Tri V) (b c : V) (i j : Fin 3) :
    d (X i) (X j) ≤ residue d X b c i + residue d X b c j := by
  unfold residue
  linarith only [h.even (X i) b (X j), h.even (X i) c (X j)]

theorem adjacent (h : Valid d) (X : Tri V) (b c : V) (i : Fin 3) :
    total d X (X i) ≤ (∑ j, residue d X b c j) + residue d X b c i := by
  rw [total,Fin.sum_univ_three,Fin.sum_univ_three]
  fin_cases i <;> simp only [h.zero,Fin.zero_eta,Fin.reduceFinMk] <;>
    linarith only [h.via_pair X b c 0 1,h.via_pair X b c 0 2,h.via_pair X b c 1 2,
      h.via_pair X b c 1 0,h.via_pair X b c 2 0,h.via_pair X b c 2 1]

theorem middle (h : Valid d) (diam : Diameter d P Q) (t r X : Tri V) (b c : V) :
    3*error d P Q t ≤ 6*(∑ i, defect d (t i) (r i)) + 9*(∑ i, defect d (X i) (r i)) +
      17/2 * (∑ i, residue d X b c i) := by
  have localBound (i : Fin 3) :
      error d P Q t ≤ 2*(∑ j, defect d (t j) (r j)) + 2*(∑ j, defect d (X j) (r j)) +
        (∑ j, residue d X b c j) + 3*defect d (X i) (r i) + (11/2)*residue d X b c i := by
    have charge : 3*d (X i) (target P Q (near d P Q (X i))) ≤
        3*defect d (X i) (r i) + 9/2*residue d X b c i := by
      unfold residue
      linarith only [h.rounding diam (X i) (r i),h.rounding diam (X i) b,h.rounding diam (X i) c]
    linarith only [h.via P Q t (X i),h.stretch t r X (X i),h.adjacent X b c i,charge]
  have sum := sum_le_sum (s := univ) (fun i _ => localBound i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum] at sum
  push_cast at sum
  linarith only [sum]

/-- The total length inside one branch, with its shared terminals. -/
def length (d : V → V → ℝ) (t r X : Tri V) (a b c : V) :=
  ∑ i, (d (t i) (r i) + d a (r i) + d (X i) (r i) + d (X i) b + d (X i) c)

theorem half_budget (h : Valid d) (diam : Diameter d P Q) (t r X : Tri V) (a b c : V) :
    length d t r X a b c + error d P Q t / 2 ≤ 15 := by
  have nn : 0 ≤ ∑ i, residue d X b c i :=
    sum_nonneg (fun i _ => add_nonneg (h.defect_pos _ _) (h.defect_pos _ _))
  have hu := h.apex diam t r a
  have hx := h.middle diam t r X b c
  have bound : error d P Q t / 2 ≤
      (∑ i, defect d (t i) (r i)) + (∑ i, defect d a (r i)) +
      (∑ i, defect d (X i) (r i)) + (∑ i, residue d X b c i) := by
    linarith only [hu,hx,nn]
  simp only [length,residue,defect,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at bound ⊢
  push_cast at bound
  linarith only [bound]

end Valid

end TensorFrontier.Cubic
