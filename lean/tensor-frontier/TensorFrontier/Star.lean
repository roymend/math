import TensorFrontier.Branches

/-! # Choosing all the arms of a minor simultaneously -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern
variable {P : Pattern} {G : IncidenceGraph} {V : Type} {E : V → V → Prop}

namespace Minor
variable (M : Minor P (edgeRel G))

def sockets (G : IncidenceGraph) (u : G.V) := univ.filter (fun p => G.portOwner p = u)

theorem sockets_le (h : State.Regular G) (u : G.V) : (sockets G u).card ≤ 3 := by
  rw [sockets,← Fintype.card_subtype]
  exact (Fintype.card_congr (G.incidentPortEquiv u).symm).trans_le (h.degree u)

def hub (u : G.V) :=
  (center_exists (M.nonempty u) (sockets G u) M.tip).choose

theorem center (u : G.V) : Center (M.bag u) (sockets G u) M.tip (M.hub u) :=
  (center_exists (M.nonempty u) (sockets G u) M.tip).choose_spec

theorem hub_mem (u : G.V) : M.hub u ∈ M.bag u := (M.center u).1

def roots : G.V ↪ P.V := ⟨M.hub,fun u v e => M.separate (M.hub_mem u) (e.symm ▸ M.hub_mem v)⟩

theorem route (p) :
    ∃ L, Arm (M.bag (G.portOwner p)) (M.hub (G.portOwner p)) (M.tip p) L :=
  (M.connected _ _ (M.hub_mem _) _ (M.tip_mem p)).arm

def leg (p) := (M.route p).choose

theorem arm (p) :
    Arm (M.bag (G.portOwner p)) (M.hub (G.portOwner p)) (M.tip p) (M.leg p) :=
  (M.route p).choose_spec

def count (p) (v) := load (M.leg p) (M.tip p) v

variable {p q : G.E × Bool} {v : P.V}

theorem inside (h : 0 < M.count p v) : v ∈ M.bag (G.portOwner p) :=
  (M.arm p).inside h

theorem at_hub (p) (u) : M.count p (M.hub u) = if G.portOwner p = u then 1 else 0 := by
  split
  · rename_i h
    rw [← h]
    exact (M.arm p).start
  · rename_i h
    exact Nat.eq_zero_of_not_pos fun hv => h (M.separate (M.inside hv) (M.hub_mem u))

theorem collision (reg : State.Regular G) (ne : p ≠ q) (l : 0 < M.count p v)
    (r : 0 < M.count q v) : M.hub (G.portOwner p) = v := by
  have e := M.separate (M.inside r) (M.inside l)
  have ar := M.arm q
  rw [e] at ar
  refine (M.center _).meet (M.connected _) ?_ (sockets_le reg _)
    (by simp [sockets]) (by simp [sockets,e]) ne (M.arm p) ar l r
  intro i hi
  exact (mem_filter.mp hi).2 ▸ M.tip_mem i

theorem leg_apart (reg : State.Regular G) (ne : p ≠ q) : Disjoint (M.leg p) (M.leg q) := by
  apply disjoint_left.mpr
  intro i a b
  have pos {w} (h : i ∈ M.leg w) :
      0 < M.count w (P.Lend i) ∧ 0 < M.count w (P.Rend i) :=
    ⟨(hit_of h).1.trans_le (Nat.le_add_right ..),(hit_of h).2.trans_le (Nat.le_add_right ..)⟩
  have he := (M.collision reg ne (pos a).1 (pos b).1).symm.trans
    (M.collision reg ne (pos a).2 (pos b).2)
  contradiction

theorem link_apart (e : G.E) (p) : Disjoint {M.link e} (M.leg p) :=
  disjoint_singleton_left.mpr fun h => M.external e _ ((M.arm p).ends h)

end Minor
end TensorFrontier.Hom
