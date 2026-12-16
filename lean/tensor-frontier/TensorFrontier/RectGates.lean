import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-!
# Symmetric circuits for a rectangular array of variables

The model follows §2.2 of Dawar, Pago and Seppelt (arXiv:2502.06740).
Every used input label occurs once. The child multiset counts parallel
wires with multiplicity. The two sides are permuted independently.
The orbit bound allows a choice of extension at every permutation,
without requiring these choices to form an action on the gates.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

abbrev Rearrange (X Y : Type) := Equiv.Perm X × Equiv.Perm Y
abbrev Moves (n m : ℕ) := Rearrange (Fin n) (Fin m)
abbrev Label (F X Y : Type) := F ⊕ X × Y
abbrev Op (F X Y : Type) := Label F X Y ⊕ Bool
abbrev Poly (F X Y : Type) [Field F] := MvPolynomial (X × Y) F

variable {X Y F R : Type} [Field F]

def change (p : Rearrange X Y) : Label F X Y → Label F X Y :=
  Sum.map id (fun z => (p.1 z.1,p.2 z.2))

def liftOp (p : Rearrange X Y) : Op F X Y → Op F X Y :=
  Sum.map (change p) id

def leaf : Label F X Y → Poly F X Y := Sum.elim MvPolynomial.C MvPolynomial.X

def join [CommSemiring R] (b : Bool) (s : Multiset R) := if b then s.prod else s.sum

def combine (u : Label F X Y → R) [CommSemiring R] (op : Op F X Y) (s : Multiset R) :=
  Sum.elim u (fun b => join b s) op

structure Circuit (F X Y : Type) [Field F] where
  G : Type
  [finite : Fintype G]
  root : G
  level : G → ℕ
  op : G → Op F X Y
  children : G → Multiset G
  earlier : ∀ g h, h ∈ children g → level h < level g
  rooted : ∀ h, h ≠ root ↔ ∃ g, h ∈ children g
  inputs : ∀ g i, op g = .inl i → children g = 0
  uniqueLabel : ∀ g h i, op g = .inl i → op h = .inl i → g = h
  val : G → Poly F X Y
  computes : ∀ g, val g = combine leaf (op g) ((children g).map val)

attribute [instance] Circuit.finite

namespace Circuit
variable (D : Circuit F X Y)

def size := Fintype.card D.G + ∑ g, (D.children g).card

def Extends (p : Rearrange X Y) (s : Equiv.Perm D.G) :=
  s D.root = D.root ∧ (∀ g, D.op (s g) = liftOp p (D.op g)) ∧
  ∀ g, D.children (s g) = (D.children g).map s

def Rigid := ∀ p, ∃! s, D.Extends p s

def Orbits [Fintype X] [Fintype Y] (b : ℕ) :=
  ∃ lift : Rearrange X Y → Equiv.Perm D.G, (∀ p, D.Extends p (lift p)) ∧
    ∀ g, (univ.image (fun p => lift p g)).card ≤ b

theorem Rigid.orbits [Fintype X] [Fintype Y] {D : Circuit F X Y}
    (h : D.Rigid) {b : ℕ} (le : D.size ≤ b) : D.Orbits b := by
  choose lift e using fun p => (h p).exists
  exact ⟨lift,e,fun _ => (card_le_univ _).trans ((Nat.le_add_right ..).trans le)⟩

theorem induction {P : D.G → Prop}
    (step : ∀ g, (∀ h ∈ D.children g, P h) → P g) (g : D.G) : P g := by
  suffices ∀ t, ∀ g, D.level g < t → P g from this _ g (Nat.lt_succ_self _)
  intro t
  induction t with
  | zero => intro g h;omega
  | succ t ih =>
    intro g e
    exact step g fun h he => ih h ((D.earlier g h he).trans_le (by omega))

end Circuit

end TensorFrontier.Hom.Rectangular
