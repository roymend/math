import TensorFrontier.LineScore

/-! # Counting the three external edges and the 30 internal lines -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

variable (G : Network V) (D : Plug X)
  (v : V) (l : Line) {d : Vertex V X → Vertex V X → ℝ}

def tips (v : V) : Tri (Vertex V X) := fun i => old v (.terminal i)

def external (d : Vertex V X → Vertex V X → ℝ) :=
  ∑ i, d (tips v i) (tips (G.mate (v,i)).1 (G.mate (v,i)).2)

def marked (d : Vertex V X → Vertex V X → ℝ) (m : Mark) :=
  d (port v m).1 (start G D v m).1

theorem old_sum (d : Vertex V X → Vertex V X → ℝ) :
    ∑ a : Node, outgoing G D d (old v a) = external G v d + ∑ l, rim D v l d := by
  let f (q : Port Node) := d (old v q.1) ((replace G D).dst (old v q.1) q.2)
  have eq (m : Mark) : f (entry m) = marked G D v d m := by
    change d (port v m).1 (splice G D (port v m)).1 = _
    rw [splice_port]
    rfl
  have h := entry.sum_comp f
  rw [Fintype.sum_prod_type] at h
  change (∑ a : Node, ∑ i, f (a,i)) = _
  rw [← h]
  simp_rw [eq]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rfl

variable [Fintype V] [Fintype X]

def internal (d : Vertex V X → Vertex V X → ℝ) :=
  ∑ l, cost D v l d

theorem per_block (h : Valid d) :
    (∑ x : Block X, outgoing G D d (v,x)) = external G v d + 2 * internal D v d := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ a : Node, outgoing G D d (old v a)) +
    (∑ l : Line, ∑ z : Site X, outgoing G D d (inner v l z)) = _
  rw [old_sum,add_assoc,← sum_add_distrib, internal,mul_sum]
  exact congrArg _ (sum_congr rfl (fun l _ => total_line G D v l h))

theorem split_score (h : Valid d) :
    (replace G D).score d = (∑ v, internal D v d) + (∑ v, external G v d)/2 := by
  change (∑ p : Vertex V X, outgoing G D d p) / 2 = _
  rw [Fintype.sum_prod_type]
  simp_rw [per_block G D _ h]
  rw [sum_add_distrib,← mul_sum]
  ring

end Girth

end TensorFrontier.Cubic
