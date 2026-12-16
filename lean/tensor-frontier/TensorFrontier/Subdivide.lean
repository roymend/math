import TensorFrontier.Star
import TensorFrontier.Packing

/-! # From subcubic minors to layouts and thence to a short flow -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern
variable {P : Pattern} {G : IncidenceGraph} {V : Type} {E : V → V → Prop}

namespace Minor
variable (M : Minor P (edgeRel G))

def strand (e : G.E) := {M.link e} ∪ (M.leg (e,false) ∪ M.leg (e,true))

variable (reg : State.Regular G) (simple : Simple G)

include reg simple in
theorem apart (e f : G.E) (ne : e ≠ f) : Disjoint (M.strand e) (M.strand f) := by
  have h (b c : Bool) : (e,b) ≠ (f,c) := fun a => ne (congrArg Prod.fst a)
  simp only [strand,Finset.disjoint_union_left,Finset.disjoint_union_right]
  exact ⟨⟨disjoint_singleton.mpr (fun eq => ne (M.link_inj simple eq)),
    (M.link_apart _ _).symm,(M.link_apart _ _).symm⟩,⟨M.link_apart _ _,
    M.leg_apart reg (h _ _),M.leg_apart reg (h _ _)⟩,M.link_apart _ _,
    M.leg_apart reg (h _ _),M.leg_apart reg (h _ _)⟩

include reg in
theorem totals (e : G.E) (v : P.V) :
    P.hits (M.strand e) v = M.count (e,false) v + M.count (e,true) v := by
  rw [strand,hits_union (Finset.disjoint_union_right.mpr
    ⟨M.link_apart _ _,M.link_apart _ _⟩),hits_union (M.leg_apart reg (by simp)),
    (M.across e).hits,count,count,load,load]
  omega

abbrev net (G : IncidenceGraph) (reg : State.Regular G) : Net := ⟨G,reg⟩

def layout (reg : State.Regular G) (simple : Simple G) : (net G reg).Layout P where
  strand := M.strand
  apart := M.apart reg simple
  root := M.roots
  at_root := by
    intro u e
    change P.hits (M.strand e) (M.hub u) = if (net G reg).meets u e then 1 else 0
    simp only [Net.meets,net]
    rw [M.totals reg,M.at_hub,M.at_hub,IncidenceGraph.portOwner_false,IncidenceGraph.portOwner_true]
    by_cases he : G.left e = u
    · subst u
      simp [(G.loopless e).symm]
    · simp [he]
  elsewhere := by
    intro v hv
    by_cases h : ∃ p, 0 < M.count p v
    · obtain ⟨p,hp⟩ := h
      have eq (q) : M.count q v = if p = q then 2 else 0 := by
        split
        · rename_i h
          subst q
          exact (M.arm p).other v (fun e => hv ⟨_,e⟩) hp
        · rename_i ne
          exact Nat.eq_zero_of_not_pos fun hq => hv ⟨_,M.collision reg ne hp hq⟩
      refine Or.inr ⟨p.1,?_⟩
      intro f
      rw [M.totals reg,eq,eq]
      rcases p with ⟨e,b⟩
      cases b <;> simp [eq_comm]
    · left
      intro e
      have zero (p) : M.count p v = 0 := Nat.eq_zero_of_not_pos fun hp => h ⟨p,hp⟩
      rw [M.totals reg,zero,zero]

theorem member {v : P.V} (h : 0 < (M.layout reg simple).degree v) :
    ∃ u, v ∈ M.bag u := by
  by_contra! no
  have z (p) : M.count p v = 0 := Nat.eq_zero_of_not_pos fun hp => no _ (M.inside hp)
  change 0 < ∑ e, P.hits (M.strand e) v at h
  simp [M.totals reg,z] at h

def pack {L : ℕ} (W : Minor P (copies L (edgeRel G))) (reg : State.Regular G)
    (simple : Simple G) : (net G reg).Pack P L where
  layout i := (W.copy i).layout reg simple
  unique := by
    intro i j v hi hj
    obtain ⟨u,hu⟩ := (W.copy i).member reg simple hi
    obtain ⟨w,hw⟩ := (W.copy j).member reg simple hj
    exact congrArg Prod.fst (W.separate (u := (i,u)) (v := (j,w)) hu hw)


theorem small {A : ℕ} (W : Minor P (copies (3*A) (edgeRel G)))
    (reg : State.Regular G) (simple : Simple G) (pos : 0 < A) :
    ∃ B, Net.Eligible (net G reg) P B ∧ A*B ≤ min P.l P.r :=
  (W.pack reg simple).short pos rfl

end Minor
end TensorFrontier.Hom
