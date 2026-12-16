import TensorFrontier.Schema
import Mathlib.Algebra.Ring.Parity
import TensorFrontier.Pattern

/-!
# Roles, active edges and ports

A vertex color is either ordinary, a hub carrying a table index, or an
interior position on one particular wire. An active edge occurrence is
assigned one of the wires. A port is one end of a wire.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

namespace Pattern

abbrev V (P : Pattern) := P.L ⊕ P.R
abbrev Flag (P : Pattern) := P.E × Bool

def endpoint (P : Pattern) (i : P.Flag) : P.V :=
  if i.2 then .inr (P.right i.1) else .inl (P.left i.1)

@[simp] theorem left_flag (P : Pattern) (e : P.E) :
    P.endpoint (e,false) = .inl (P.left e) := rfl
@[simp] theorem right_flag (P : Pattern) (e : P.E) :
    P.endpoint (e,true) = .inr (P.right e) := rfl

theorem endpoint_surjective (P : Pattern) : Function.Surjective P.endpoint := by
  rintro (x | y)
  · obtain ⟨e,rfl⟩ := P.left_surj x
    exact ⟨(e,false),rfl⟩
  · obtain ⟨e,rfl⟩ := P.right_surj y
    exact ⟨(e,true),rfl⟩

end Pattern

structure Net where
  G : IncidenceGraph
  regular : State.Regular G

namespace Net
variable (S : Net)

abbrev V := S.G.V
abbrev E := S.G.E
abbrev Port := S.E × Bool
abbrev Key := Option S.Port
abbrev owner (p : S.Port) := S.G.portOwner p
abbrev Act (P : Pattern) := P.E → Option S.E

def pick (u : S.V) : S.Port :=
  (S.G.incidentPortEquiv u (S.regular.occupied u).some).val

@[simp] theorem owner_pick (u : S.V) : S.owner (S.pick u) = u :=
  (S.G.incidentPortEquiv u (S.regular.occupied u).some).2

theorem owner_diff (e : S.E) : S.owner (e,false) ≠ S.owner (e,true) := S.G.loopless e

inductive Role
  | plain
  | hub (u : S.V)
  | inner (e : S.E)

/-- At a hub an active wire must be incident. At an interior
position it must be the designated wire. -/
def allowed (r : S.Role) (o : Option S.E) : Prop :=
  ∀ e, o = some e → r = .inner e ∨ ∃ b, r = .hub (S.owner (e,b))

def mark (r : S.Role) (o : Option S.E) (p : S.Port) : ℕ :=
  if o = some p.1 ∧ r = .hub (S.owner p) then 1 else 0

/-- The last argument identifies an independently chosen sign bit. -/
def charge (r : S.Role) (o : Option S.E) (k : S.Key) : ℕ :=
  match r,k with
  | .inner _,none => if o = none then 0 else 1
  | .hub u,some p =>
    if S.owner p = u then S.mark r o p + S.mark r o (S.pick u) else 0
  | _,_ => 0

variable {S} {P : Pattern}

def steps (a : S.Act P) := (univ.filter fun i => a i ≠ none).card

def active (a : S.Act P) (v : P.V) : Finset P.Flag :=
  univ.filter fun i => P.endpoint i = v ∧ a i.1 ≠ none

def used (a : S.Act P) := univ.filter fun v => (active a v).Nonempty

def marks (r : P.V → S.Role) (a : S.Act P) (p : S.Port) :=
  ∑ i : P.Flag, S.mark (r (P.endpoint i)) (a i.1) p

def localMarks (r : P.V → S.Role) (a : S.Act P) (v : P.V) (p : S.Port) :=
  ∑ i ∈ active a v, S.mark (r v) (a i.1) p

def Valid (r : P.V → S.Role) (a : S.Act P) :=
  ∀ i : P.Flag, S.allowed (r (P.endpoint i)) (a i.1)

def Balanced (r : P.V → S.Role) (a : S.Act P) :=
  ∀ (v : P.V) (k : S.Key), Even (∑ i ∈ active a v, S.charge (r v) (a i.1) k)

/-- We use this class only to choose a noncancelling constituent.
No reverse implication from parity to graph containment is needed. -/
structure Flow (r : P.V → S.Role) (a : S.Act P) : Prop where
  valid : Valid r a
  once : ∀ p, marks r a p = 1
  balance : Balanced r a

def Eligible (S : Net) (P : Pattern) (B : ℕ) : Prop :=
  ∃ (a : S.Act P) (r : P.V → S.Role), steps a ≤ B ∧ Flow r a

theorem active_iff {a : S.Act P} {v : P.V} {i : P.Flag} :
    i ∈ active a v ↔ P.endpoint i = v ∧ a i.1 ≠ none := by
  simp [active]

theorem used_iff {a : S.Act P} {v : P.V} :
    v ∈ used a ↔ (active a v).Nonempty := by simp [used]

theorem used_of {a : S.Act P} {i : P.Flag} (hi : a i.1 ≠ none) :
    P.endpoint i ∈ used a := used_iff.mpr ⟨i,active_iff.mpr ⟨rfl,hi⟩⟩

theorem used_le (a : S.Act P) : (used a).card ≤ 2 * steps a := by
  let T := (univ.filter fun i => a i ≠ none) ×ˢ (univ : Finset Bool)
  have h : used a ⊆ T.image P.endpoint := by
    intro v hv
    obtain ⟨i,hi⟩ := used_iff.mp hv
    obtain ⟨h₁,h₂⟩ := active_iff.mp hi
    exact mem_image.mpr ⟨i,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₂⟩,mem_univ _⟩,h₁⟩
  apply ((card_le_card h).trans card_image_le).trans_eq
  simp [T,steps,Nat.mul_comm]

end Net
end TensorFrontier.Hom
