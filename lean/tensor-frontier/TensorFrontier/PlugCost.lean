import TensorFrontier.RisingGraph
import TensorFrontier.TerminalCost

/-!
# The cost of crossing one modified bipartite graph

Write T and F for the locations of the two shores. At index o the
zero matching is replaced by the edge from u to F(o). The other end
is connected by a separate edge from T(o) to v.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

open Valid

variable {d : V → V → ℝ} {a b u v P Q : V} {e f : ℝ}

/-- The two certificates needed for one internal connection.
The second inequality controls a route up to its last edge. -/
structure Route (d : V → V → ℝ) (u v : V) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  first : ∃ w, defect d u w ≤ e
  last : ∃ w, d u w + 2 * defect d w v ≤ 2*e

theorem Route.join [Fintype V] (h : Valid d) (r : Route d a v e) (s : Route d b v f) :
    d a b ≤ 2 * (e + f) := by
  obtain ⟨x,hx⟩ := r.last
  obtain ⟨y,hy⟩ := s.last
  linarith only [hx,hy,h.tri a x b,h.tri x y b,h.sym y b,h.even x v y]

theorem Route.round [Fintype V] (h : Valid d) (diam : Diameter d P Q) (r : Route d u v e) :
    d u (target P Q (near d P Q u)) ≤ 4*e := by
  obtain ⟨x,hx⟩ := r.first
  linarith only [hx,h.rounding diam u x]

namespace Plug
variable (D : Plug X) (T F : X → V)

def source (u : V) (x : X) : V := if x = D.origin then u else T x

def span (d : V → V → ℝ) (u v : V) [Fintype X] :=
  (∑ x, d (D.source T u x) (F x)) +
  (∑ x, d (T x) (F (D.link 1 x))) + (∑ x, d (T x) (F (D.link 2 x))) +
  d (T D.origin) v

variable [Fintype X]

def capacity (X : Type) [Fintype X] : ℝ := 3 * Fintype.card X + 1

def loss (d : V → V → ℝ) (u v : V) := capacity X - D.span T F d u v

theorem split_loss (d : V → V → ℝ) (u v : V) :
    D.loss T F d u v =
      (∑ x, defect d (D.source T u x) (F x)) +
      (∑ x, defect d (T x) (F (D.link 1 x))) +
      (∑ x, defect d (T x) (F (D.link 2 x))) +
      defect d (T D.origin) v := by
  simp only [loss,capacity,span,defect,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  ring

theorem via_matching [Fintype V] (h : Valid d) (u : V) :
    d u (T D.origin) ≤
      2*(∑ x, defect d (D.source T u x) (F x)) +
      2*(∑ x, defect d (T x) (F (D.link 1 x))) := by
  have step (x : X) :
      d u (T ((D.link 1).symm x)) ≤ d u (D.source T u x) +
        2 * defect d (D.source T u x) (F x) +
        2 * defect d (T ((D.link 1).symm x)) (F x) := by
    linarith only [h.tri u (D.source T u x) (T ((D.link 1).symm x)),
      h.even (D.source T u x) (F x) (T ((D.link 1).symm x))]
  have sum := sum_le_sum (s := univ) (fun x _ => step x)
  have dst : (∑ x, d u (T ((D.link 1).symm x))) = ∑ x, d u (T x) :=
    Equiv.sum_comp (D.link 1).symm (fun x => d u (T x))
  have edge : (∑ x, defect d (T ((D.link 1).symm x)) (F x)) =
      ∑ x, defect d (T x) (F (D.link 1 x)) := by
    refine sum_equiv (D.link 1).symm (by simp) fun x _ => ?_
    rw [apply_symm_apply]
  have tel : (∑ x, d u (D.source T u x)) =
      (∑ x, d u (T x)) - d u (T D.origin) := by
    have localEq (x : X) : d u (D.source T u x) =
        d u (T x) - (if x = D.origin then d u (T D.origin) else 0) := by
      by_cases e : x = D.origin <;> simp [source,e,h.zero]
    simp_rw [localEq,sum_sub_distrib]
    simp
  simp only [sum_add_distrib, ← mul_sum,edge,dst,tel] at sum
  linarith only [sum]

theorem route [Fintype V] (h : Valid d) (u v : V) :
    Route d u v (D.loss T F d u v) := by
  have a : defect d u (F D.origin) ≤ ∑ x, defect d (D.source T u x) (F x) := by
    have p := single_le_sum (s := univ)
      (fun x _ => h.defect_pos (D.source T u x) (F x)) (mem_univ D.origin)
    simpa only [source, ↓reduceIte] using p
  have b (i : Letter) : 0 ≤ ∑ x, defect d (T x) (F (D.link i x)) :=
    sum_nonneg (fun _ _ => h.defect_pos ..)
  rw [split_loss]
  have nn := h.defect_pos (T D.origin) v
  refine ⟨?_,⟨F D.origin,?_⟩,⟨T D.origin,?_⟩⟩
  · linarith only [h.defect_pos u (F D.origin),a,b 1,b 2,nn]
  · linarith only [a,b 1,b 2,nn]
  · linarith only [D.via_matching T F h u,b 2]

end Plug

end Girth

end TensorFrontier.Cubic
