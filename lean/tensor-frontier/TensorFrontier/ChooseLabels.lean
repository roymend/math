import TensorFrontier.ProjectedLabel

/-!
# Simultaneously rounding the two decoding rules

Fix the distributions on the opposite side. Each vertex can choose
a best label independently. Apply the argument once on each side.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X Y E V : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype V]

theorem choose_label [Nonempty X] (v : E → V) (p : V → Weight X)
    (g : E → X → ℝ) (pos : ∀ e x, 0 ≤ g e x) :
    ∃ b : V → X, (∑ e, ∑ x, (p (v e)).val x * g e x) ≤ ∑ e, g e (b (v e)) := by
  let total (i : V) (x : X) := ∑ e with v e = i, g e x
  have maximizer (i : V) : ∃ x, ∀ y, total i y ≤ total i x := by
    obtain ⟨x,_,h⟩ := exists_max_image univ (total i) univ_nonempty
    exact ⟨x,fun y => h y (mem_univ _)⟩
  choose b hb using maximizer
  refine ⟨b,?_⟩
  rw [← sum_fiberwise univ v,← sum_fiberwise univ v (fun e => g e (b (v e)))]
  refine sum_le_sum fun i _ => ?_
  have h : 0 ≤ total i (b i) := sum_nonneg fun e _ => pos e _
  calc
    _ = ∑ x, (p i).val x * total i x := by
      unfold total
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    _ ≤ ∑ x, (p i).val x * total i (b i) := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hb i x) ((p i).positive _)
    _ ≤ total i (b i) := by rw [← sum_mul]; exact mul_le_of_le_one_left h (p i).bound
    _ = _ := sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

def win (π : X → Y) (j : X) (i : Y) : ℝ := if π j = i then 1 else 0

theorem pure_labels [Nonempty X] [Nonempty Y] {U : Type} [Fintype U]
    (x : E → U) (y : E → V) (π : E → X → Y) (b : U → Weight X) (a : V → Weight Y) :
    ∃ (f : U → X) (g : V → Y),
      (∑ e, matchValue (π e) (b (x e)) (a (y e))) ≤
        ∑ e, win (π e) (f (x e)) (g (y e)) := by
  obtain ⟨f,hf⟩ := choose_label x b (fun e i => (a (y e)).val (π e i))
    (fun e _ => (a (y e)).positive _)
  obtain ⟨g,hg⟩ := choose_label y a (fun e j => win (π e) (f (x e)) j)
    (by intros; unfold win; split <;> simp)
  refine ⟨f,g,hf.trans (le_trans (le_of_eq ?_) hg)⟩
  exact sum_congr rfl fun e _ => by simp [win]

end TensorFrontier.Cubic.Parity.Projection
