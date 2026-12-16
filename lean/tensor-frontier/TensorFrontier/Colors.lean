import TensorFrontier.Hubs
import TensorFrontier.Relabel
import TensorFrontier.Tallies

/-!
# Labeled base colors and independent translations of the wires

All differences in the elementary abelian 2-group are allowed. This
removes any ordering or Gray-code requirement on the interior labels.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net

structure Kit where
  S : Net
  A : Type
  [finiteA : Fintype A]
  [groupA : AddCommGroup A]
  xor : ∀ x : A, x+x=0
  ordinary : ℕ
  serial : ℕ
  extra : ℕ

attribute [instance] Kit.finiteA Kit.groupA

namespace Kit
variable (D : Kit)
abbrev q := Fintype.card D.A
abbrev Tuple (u : D.S.V) := D.S.G.Incident u → D.A
abbrev Base := Fin D.ordinary ⊕ ((Σ u, D.Tuple u) ⊕ D.S.E × D.A × Fin D.serial)
abbrev Color := D.Base × Fin D.extra
abbrev Tags := D.Color × D.Color
abbrev Table := D.S.G.TableVar D.q
abbrev Shifts := D.S.E → D.A
abbrev Ends := D.S.Port → D.A
abbrev Diff := D.S.E × D.A

def role : D.Base → D.S.Role
  | .inl _ => .plain
  | .inr (.inl z) => .hub z.1
  | .inr (.inr z) => .inner z.1

def showAt (e : D.S.E) : D.Base → D.A
  | .inl _ => 0
  | .inr (.inl z) =>
    if h : D.S.G.left e = z.1 ∨ D.S.G.right e = z.1 then z.2 ⟨e,h⟩ else 0
  | .inr (.inr z) => z.2.1

def shift (g : D.Shifts) : D.Base → D.Base
  | .inl i => .inl i
  | .inr (.inl z) => .inr (.inl ⟨z.1,fun e => z.2 e + g e.val⟩)
  | .inr (.inr z) => .inr (.inr (z.1,z.2.1 + g z.1,z.2.2))

theorem twice (x y : D.A) : x + y + y = x := by rw [add_assoc,D.xor,add_zero]

theorem shift_twice (g : D.Shifts) (c : D.Base) : D.shift g (D.shift g c) = c := by
  rcases c with i | ⟨u,z⟩ | ⟨e,x,j⟩ <;> simp [shift,D.twice]

def translation (g : D.Shifts) : D.Base ≃ D.Base :=
  ⟨D.shift g,D.shift g,D.shift_twice g,D.shift_twice g⟩

@[simp] theorem shift_role (g : D.Shifts) (c : D.Base) : D.role (D.shift g c) = D.role c := by
  rcases c with i | ⟨u,z⟩ | ⟨e,x,j⟩ <;> rfl

theorem show_shift (g : D.Shifts) (c : D.Base) (e : D.S.E)
    (h : D.S.allowed (D.role c) (some e)) :
    D.showAt e (D.shift g c) = D.showAt e c + g e := by
  specialize h e rfl
  rcases c with i | ⟨u,z⟩ | ⟨f,x,j⟩
  · simp [role] at h
  · obtain ⟨b,hb⟩ := (show ∃ b, u = D.S.owner (e,b) by simpa [role] using h)
    have he : D.S.G.left e = u ∨ D.S.G.right e = u := by
      cases b
      · exact Or.inl hb.symm
      · exact Or.inr hb.symm
    simp [showAt,shift,he]
  · have he : f = e := by simpa [role] using h
    subst f
    rfl

variable {P : Pattern}

def roles (x : P.V → D.Base) := D.role ∘ x

def portValues (x : P.V → D.Base) (a : D.S.Act P) (h : Flow (D.roles x) a) : D.Ends :=
  fun p => D.showAt p.1 (x (h.hub (D.S.owner p)))

def tag (x : P.V → D.Base) (z : P.V → Fin D.extra) (e : P.E) : D.Tags :=
  ((x (.inl (P.left e)),z (.inl (P.left e))),
    (x (.inr (P.right e)),z (.inr (P.right e))))

@[simp] theorem roles_shift (g : D.Shifts) (x : P.V → D.Base) :
    D.roles (D.shift g ∘ x) = D.roles x := funext fun _ => D.shift_role _ _

theorem hub_incident (p : D.S.Port) :
    D.S.G.left p.1 = D.S.owner p ∨ D.S.G.right p.1 = D.S.owner p := by
  rcases p with ⟨e,b⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

end Kit
end TensorFrontier.Hom
