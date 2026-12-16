import TensorFrontier.PlugScore
import TensorFrontier.RouteBudget

/-! # Every admissible metric is bounded by the original cut plus the offset -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

variable (G : Network V) (D : Plug X)
  (v : V) (l : Line) {d : Vertex V X → Vertex V X → ℝ}

open Node Plug
variable [Fintype V] [Fintype X] {A B : Vertex V X}

theorem route (h : Valid d) :
    Route d (endAt v l true) (endAt v l false) (capacity X - cost D v l d) :=
  D.route _ _ h _ _

theorem branch_bound (h : Valid d) (diam : Diameter d A B) (j : Bool) :
    error d A B (tips v) / 2 ≤ ∑ i, ∑ k, (capacity X - cost D v (i,j,k) d) := by
  have witness : Branch d (tips v) (fun i => old v (row i j))
      (fun i => old v (middle i j)) (old v (apex j)) (old v (side j false))
      (old v (side j true)) (fun i k => capacity X - cost D v (i,j,k) d) :=
    ⟨fun i => route D v (i,j,0) h,fun i => route D v (i,j,1) h,
      fun i => route D v (i,j,2) h,fun i => route D v (i,j,3) h,
      fun i => route D v (i,j,4) h⟩
  exact witness.budget h diam

theorem inside (h : Valid d) (diam : Diameter d A B) :
    internal D v d + error d A B (tips v) ≤ 30 * capacity X := by
  have le : error d A B (tips v) ≤ ∑ l : Line, (capacity X - cost D v l d) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm, Fintype.sum_bool]
    linarith only [branch_bound D v h diam true,branch_bound D v h diam false]
  rw [sum_sub_distrib,sum_const,card_univ,card_line,nsmul_eq_mul] at le
  push_cast at le
  unfold internal
  linarith only [le]

def rounded (d : Vertex V X → Vertex V X → ℝ) (A B : Vertex V X) (v : V) :=
  Cubic.choose d A B (tips v)

theorem joins (h : Valid d) (A B : Vertex V X) :
    (∑ v, external G v d)/2 ≤ (∑ v, error d A B (tips v)) + G.value (rounded d A B) := by
  let f := rounded d A B
  let g (z : Port V) := d (tips z.1 z.2) (target A B (f z.1))
  have at_port (v : V) (i : Fin 3) :
      d (tips v i) (tips (G.mate (v,i)).1 (G.mate (v,i)).2) ≤
        g (v,i) + cut f v (G.dst v i) + g (G.mate (v,i)) :=
    bridge h A B _ _ _ _
  have bound := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ) (fun i _ => at_port v i))
  simp only [sum_add_distrib] at bound
  rw [G.reverse g] at bound
  change (∑ v, ∑ i, d (tips v i) (tips (G.mate (v,i)).1 (G.mate (v,i)).2))/2 ≤
    (∑ v, ∑ i, g (v,i)) + (∑ v, ∑ i, cut f v (G.dst v i))/2
  linarith only [bound]

def overhead (X : Type) [Fintype X] : ℝ := 30 * capacity X

def result (G : Network V) (X : Type) [Fintype X] : ℝ :=
  overhead X * Fintype.card V + G.maxCut

theorem upper [Nonempty V] (d : Vertex V X → Vertex V X → ℝ) (h : Valid d) :
    (replace G D).score d ≤ result G X := by
  have : Nonempty (Block X) := ⟨.inl (terminal 0)⟩
  obtain ⟨A,B,diam⟩ := has_diameter d
  rw [split_score G D h]
  have local_sum := sum_le_sum (s := univ) (fun v _ => inside D v h diam)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at local_sum
  unfold result overhead
  linarith only [local_sum,joins G h A B,G.cut_le (rounded d A B)]

end Girth

end TensorFrontier.Cubic
