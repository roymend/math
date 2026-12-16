import TensorFrontier.Junction
import TensorFrontier.Roles

/-! # Minor models using connected, disjoint vertex sets -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern
variable {P : Pattern} {G : IncidenceGraph} {V : Type} {E : V → V → Prop}

structure Minor (P : Pattern) {V : Type} (E : V → V → Prop) where
  bag : V → Finset P.V
  nonempty : ∀ x, (bag x).Nonempty
  connected : ∀ x, Connected (bag x)
  separate : ∀ {u v z}, z ∈ bag u → z ∈ bag v → u = v
  join : ∀ {u v}, E u v → ∃ x ∈ bag u, ∃ y ∈ bag v, P.Adj x y

/-- Disjoint union of graphs with a given edge relation. The directions
merely enumerate the required undirected adjacencies. -/
def copies (L : ℕ) (E : V → V → Prop) (u v : Fin L × V) := u.1 = v.1 ∧ E u.2 v.2

def edgeRel (G : IncidenceGraph) (u v : G.V) :=
  ∃ e, G.left e = u ∧ G.right e = v

def Simple (G : IncidenceGraph) : Prop :=
  ∀ e f, (G.left e = G.left f ∧ G.right e = G.right f) ∨
    (G.left e = G.right f ∧ G.right e = G.left f) → e=f

namespace Minor
variable {L : ℕ}

def copy (M : Minor P (copies L E)) (i : Fin L) : Minor P E where
  bag u := M.bag (i,u)
  nonempty _ := M.nonempty _
  connected _ := M.connected _
  separate hx hy := congrArg Prod.snd (M.separate hx hy)
  join h := M.join (u := (i,_)) (v := (i,_)) ⟨rfl,h⟩

variable (M : Minor P (edgeRel G))

theorem link_exists (e : G.E) : ∃ j : P.E, ∃ x ∈ M.bag (G.left e),
    ∃ y ∈ M.bag (G.right e), P.Between j x y := by
  obtain ⟨x,hx,y,hy,j,hj⟩ := M.join ⟨e,rfl,rfl⟩
  exact ⟨j,x,hx,y,hy,hj⟩

def link (e : G.E) := (M.link_exists e).choose

def tip (p : G.E × Bool) :=
  if p.2 then (M.link_exists p.1).choose_spec.choose_spec.2.choose
  else (M.link_exists p.1).choose_spec.choose

theorem tip_mem (p : G.E × Bool) : M.tip p ∈ M.bag (G.portOwner p) := by
  rcases p with ⟨e,b⟩
  cases b
  · exact (M.link_exists e).choose_spec.choose_spec.1
  · exact (M.link_exists e).choose_spec.choose_spec.2.choose_spec.1

theorem across (e : G.E) : P.Between (M.link e) (M.tip (e,false)) (M.tip (e,true)) :=
  (M.link_exists e).choose_spec.choose_spec.2.choose_spec.2

theorem agree {p q : G.E × Bool} (he : M.tip p = M.tip q) :
    G.portOwner p = G.portOwner q :=
  M.separate (M.tip_mem p) (he.symm ▸ M.tip_mem q)

theorem link_inj (simple : Simple G) : Function.Injective M.link := by
  intro e f h
  have he := M.across e
  rw [h] at he
  have hf := M.across f
  apply simple e f
  rcases he with ⟨a,b⟩|⟨a,b⟩ <;> rcases hf with ⟨c,d⟩|⟨c,d⟩
  · exact Or.inl ⟨M.agree (a.symm.trans c),M.agree (b.symm.trans d)⟩
  · exact Or.inr ⟨M.agree (a.symm.trans c),M.agree (b.symm.trans d)⟩
  · exact Or.inr ⟨M.agree (b.symm.trans d),M.agree (a.symm.trans c)⟩
  · exact Or.inl ⟨M.agree (b.symm.trans d),M.agree (a.symm.trans c)⟩

theorem external (e : G.E) (u : G.V) :
    ¬(P.Lend (M.link e) ∈ M.bag u ∧ P.Rend (M.link e) ∈ M.bag u) := by
  rintro ⟨hl,hr⟩
  apply G.loopless e
  have h : M.tip (e,false) ∈ M.bag u ∧ M.tip (e,true) ∈ M.bag u := by
    rcases M.across e with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨a ▸ hl,b ▸ hr⟩
    · exact ⟨b ▸ hr,a ▸ hl⟩
  exact (M.separate (M.tip_mem _) h.1).trans (M.separate h.2 (M.tip_mem _))

end Minor

end TensorFrontier.Hom
