import TensorFrontier.Parity
import TensorFrontier.Width
import Mathlib.Data.ZMod.Basic
import OAI.Hierarchy.GraphCutFamily

/-!
# Projecting a vertex cut to the selected graph

Label hubs by their vertices and wire interiors by the left endpoint.
For every edge across the induced cut, some boundary vertex witnesses
one of its two endpoints. This only uses parity, so repeated edges
and additional even components cause no difficulty.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Pattern

structure Shadow (G : IncidenceGraph) (P : Pattern) where
  hub : G.V → P.V
  label : P.V → G.V
  recover : Function.LeftInverse label hub
  cross : ∀ (U : Finset P.V) (e : G.E),
    ¬(hub (G.left e) ∈ U ↔ hub (G.right e) ∈ U) →
    ∃ x ∈ boundary U, label x = G.left e ∨ label x = G.right e

namespace Net

def anchor (S : Net) : S.Role → S.V
  | .plain => S.G.left S.regular.edge.some
  | .hub u => u
  | .inner e => S.G.left e

namespace Flow
variable {S : Net} {P : Pattern} {r : P.V → S.Role} {a : S.Act P}
  (h : Flow r a)
include h

theorem pinned (i : P.Flag) (e : S.E) (he : a i.1 = some e) :
    S.anchor (r (P.endpoint i)) = S.G.left e ∨
    S.anchor (r (P.endpoint i)) = S.G.right e := by
  rcases h.valid i e he with eq|⟨(_|_),eq⟩
  · rw [eq]; exact Or.inl rfl
  · rw [eq]; exact Or.inl rfl
  · rw [eq]; exact Or.inr rfl

theorem same_side (U : Finset P.V) (e : S.E)
    (hstay : ∀ i : P.E, a i = some e → (P.Lend i ∈ U ↔ P.Rend i ∈ U)) :
    h.hub (S.G.left e) ∈ U ↔ h.hub (S.G.right e) ∈ U := by
  let f (x : P.V) : ZMod 2 := if x ∈ U then 1 else 0
  have xor (z : ZMod 2) : z+z=0 := by
    rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]
  have hz : f (h.hub (S.G.left e)) + f (h.hub (S.G.right e)) = 0 := by
    rw [← flag_sum f r a h xor e, Fintype.sum_prod_type]
    apply sum_eq_zero
    intro i _
    rw [Fintype.sum_bool]
    by_cases he : a i = some e
    · have eq : f (P.Lend i) = f (P.Rend i) := if_congr (hstay i he) rfl rfl
      change (if a i = some e then f (P.Rend i) else 0) +
        (if a i = some e then f (P.Lend i) else 0) = 0
      rw [ite_eq_left he,ite_eq_left he,eq,xor]
    · simp [flagValue,he]
  by_cases l : h.hub (S.G.left e) ∈ U <;>
    by_cases t : h.hub (S.G.right e) ∈ U <;> simp [f,l,t] at hz ⊢

def shadow : Shadow S.G P where
  hub := h.hub
  label := S.anchor ∘ r
  recover := by intro u; simp [h.role_hub,anchor]
  cross U e no := by
    by_contra bad
    apply no
    apply h.same_side
    intro i he
    have adj : P.Adj (P.Lend i) (P.Rend i) := ⟨i,Or.inl ⟨rfl,rfl⟩⟩
    constructor
    · intro hl
      by_contra hn
      exact bad ⟨_,boundary_iff.mpr ⟨hn,_,hl,adj.symm⟩,h.pinned (i,true) e he⟩
    · intro hr
      by_contra hn
      exact bad ⟨_,boundary_iff.mpr ⟨hn,_,hr,adj⟩,h.pinned (i,false) e he⟩

end Flow
end Net
end TensorFrontier.Hom
