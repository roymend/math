import TensorFrontier.HeightBound
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! # The finite-set bound excludes all short cycles in Mathlib's sense -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

open SimpleGraph

def underlying (G : Network V) : SimpleGraph V :=
  ⟨G.Adj,⟨fun x y => G.sym x y⟩,⟨G.ir⟩⟩

theorem Large.egirth {G : Network V} (h : Large G g) :
    g ≤ (underlying G).egirth := by
  refine le_egirth.mpr fun v p c => ?_
  have size : p.support.toFinset.card ≤ p.length := by
    have eq : p.support.toFinset = p.support.tail.toFinset := by
      calc
        _ = (v :: p.support.tail).toFinset := by rw [p.cons_tail_support]
        _ = _ := by
          rw [List.toFinset_cons, insert_eq_of_mem
            (List.mem_toFinset.mpr (Walk.end_mem_tail_support c.not_nil))]
    rw [eq]
    exact p.support.tail.toFinset_card_le.trans (by simp)
  have bound : g ≤ p.support.toFinset.card := by
    apply h
    · exact ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
    intro a ha
    have ha' := List.mem_toFinset.mp ha
    let q := p.rotate a ha'
    have cyc : q.IsCycle := c.rotate ha'
    obtain ⟨i,hi⟩ : G.Adj a q.snd := Walk.adj_snd cyc.not_nil
    obtain ⟨j,hj⟩ : G.Adj a q.penultimate := (Walk.adj_penultimate cyc.not_nil).symm
    refine ⟨i,j,fun eq => cyc.snd_ne_penultimate (hi.symm.trans (eq ▸ hj)),?_,?_⟩
    · rw [hi]
      exact List.mem_toFinset.mpr ((p.mem_support_rotate_iff a ha').mp (q.getVert_mem_support 1))
    · rw [hj]
      exact List.mem_toFinset.mpr ((p.mem_support_rotate_iff a ha').mp
        (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support cyc.not_nil)))
  exact_mod_cast bound.trans size

end Girth

end TensorFrontier.Cubic
