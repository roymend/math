import TensorFrontier.TriangleFree

/-!
# Counting each branch and joining edge

Summing the three ports at every new vertex counts every internal
edge twice. The external matching gives one additional term per
terminal, charged half here and half in the other copy.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}
open Node
namespace Network
variable (G : Network V)

variable {a b c : V × Node}
open Valid
variable [Fintype V] {D : V × Node → V × Node → ℝ} {A B : V × Node}

abbrev tips (v : V) : Tri (V × Node) := fun i => (v, terminal i)

def branchSum (D : V × Node → V × Node → ℝ) (v : V) (j : Bool) :=
  Valid.length D (tips v) (fun i => (v,row i j)) (fun i => (v,middle i j))
    (v,apex j) (v,side j false) (v,side j true)

def internalSum (D : V × Node → V × Node → ℝ) (v : V) :=
  branchSum D v false + branchSum D v true

def externalSum (D : V × Node → V × Node → ℝ) (v : V) :=
  ∑ i, D (tips v i) (tips (G.mate (v,i)).1 (G.mate (v,i)).2)

set_option maxHeartbeats 800000 in
theorem local_score (h : Valid D) (v : V) :
    (∑ n : Node, ∑ i, D (v,n) (G.inflate.dst (v,n) i)) =
      2*internalSum D v + G.externalSum D v := by
  rw [Node.sum]
  simp only [internalSum,branchSum,Valid.length,externalSum,tips,Fintype.sum_bool,
    Fin.sum_univ_three,dst,inflate,rewire,h.sym]
  ring

theorem split_score (h : Valid D) :
    G.inflate.score D = (∑ v, internalSum D v) + (∑ v, G.externalSum D v)/2 := by
  rw [score,Fintype.sum_prod_type]
  simp_rw [G.local_score h]
  rw [sum_add_distrib,← mul_sum]
  ring

theorem inside (h : Valid D) (diam : Diameter D A B) (v : V) :
    internalSum D v + error D A B (tips v) ≤ 30 := by
  have s (j : Bool) : branchSum D v j + error D A B (tips v) / 2 ≤ 15 :=
    h.half_budget diam _ _ _ _ _ _
  unfold internalSum
  linarith only [s true,s false]

end Network

end TensorFrontier.Cubic
