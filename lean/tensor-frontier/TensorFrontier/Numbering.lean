import TensorFrontier.CubicEquality
import TensorFrontier.MassLift

/-!
# Numbering the vertices

We identify the local port sum with the objective on the undirected
edge set, in every numbering. Simplicity is used exactly once, to
replace a sum over three ports by a sum over the distinct neighbors.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}

namespace Network
variable (G : Network V)

variable [Fintype V] {n : ℕ}

def edge (e : Fin n ≃ V) (i j : Fin n) := G.Adj (e i) (e j)

omit [Fintype V] in
theorem edge_sym (e : Fin n ≃ V) (i j : Fin n) : G.edge e i j → G.edge e j i :=
  G.sym _ _

omit [Fintype V] in
theorem edge_ir (e : Fin n ≃ V) (i : Fin n) : ¬ G.edge e i i := G.ir _

theorem score_adj (simple : G.Simple) (d : V → V → ℝ) :
    G.score d = (∑ v, ∑ u, if G.Adj v u then d v u else 0)/2 := by
  unfold score
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have e : univ.filter (G.Adj v) = (univ : Finset (Fin 3)).image (G.dst v) := by
    ext u
    simp [Adj]
  rw [← sum_filter,e,sum_image (simple v).injOn]

theorem numbered (simple : G.Simple) (e : Fin n ≃ V) (d : Fin n → Fin n → ℝ) :
    G.score (fun u v => d (e.symm u) (e.symm v)) =
      (∑ i, ∑ j, if G.edge e i j then d i j else 0)/2 := by
  rw [G.score_adj simple,← e.sum_comp]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  by_cases yes : G.Adj (e i) (e j) <;> simp [edge,yes]

theorem edge_sum (simple : G.Simple) (e : Fin n ≃ V) {d : Fin n → Fin n → ℝ}
    (h : Valid d) :
    G.score (fun u v => d (e.symm u) (e.symm v)) =
      ∑ i, ∑ j ∈ univ.filter (fun j => i < j ∧ G.edge e i j), d i j := by
  rw [G.numbered simple e]
  let f (i j : Fin n) := if G.edge e i j then d i j else 0
  have sym (i j : Fin n) : f i j = f j i := by
    have iff : G.edge e i j ↔ G.edge e j i := ⟨G.edge_sym e _ _,G.edge_sym e _ _⟩
    simp only [f,iff,h.sym i j]
  rw [GraphPrice.ordered_sum_eq_twice_upper f (by simp [f,h.zero]) sym,mul_div_cancel_left₀ _
    (by norm_num : (2:ℝ) ≠ 0)]
  refine sum_congr rfl fun i _ => ?_
  have hf : Ioi i = univ.filter (fun j => i < j) := by ext;simp
  rw [hf,sum_filter,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases lt : i < j <;> simp [lt,f]

theorem relabel {d : Fin n → Fin n → ℝ} (e : Fin n ≃ V) (h : CAT d) :
    CAT (fun u v => d (e.symm u) (e.symm v)) := by
  obtain ⟨mass,X,mX,f,hX,h⟩ := h
  refine ⟨?_,X,mX,f ∘ e.symm,hX,fun i j => h _ _⟩
  intro w hw
  have eq (i : Fin n) :
      (∑ v, w (e i)*w v*d (e.symm (e i)) (e.symm v)) =
      ∑ j, w (e i)*w (e j)*d i j := by
    rw [← e.sum_comp]
    simp
  rw [← e.sum_comp,← e.sum_comp w]
  simp_rw [eq]
  exact mass (w ∘ e) (fun _ => hw _)

end Network

end TensorFrontier.Cubic
