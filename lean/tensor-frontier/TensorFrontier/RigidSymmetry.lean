import TensorFrontier.Rigid
import TensorFrontier.SymmetricResults

/-!
# The orbit characterization with unique extensions

The rigid model requires a unique sink, counts input orbits too, and
demands that every permutation have a unique extension. The lower
bound previously allowed any extensions with bounded image sets.
In characteristic zero these give the same class of polynomial families.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom


open OAI.Computability.VPVNP

variable {F : Type} [Field F] {P : Signed F} {n k : ℕ} {m : Model}

namespace Sym

def InputBound (F : Type) (n s : ℕ) :=
  ∀ x : Input F n, (univ.image (fun π => change π x)).card ≤ s

theorem input_bound (F : Type) (n : ℕ) : InputBound F n (n^2+1) := by
  rintro (c|x)
  · apply (card_le_card (t := {Sum.inl c}) ?_).trans (by simp)
    intro v hv
    obtain ⟨π,_,rfl⟩ := mem_image.mp hv
    exact mem_singleton_self _
  · have h : (univ.image (fun π : Γ n => change π (Sum.inr x : Input F n))) ⊆
        univ.image (Sum.inr : Cell n → Input F n) := by
      intro v hv
      obtain ⟨π,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨atCell π x,mem_univ _,rfl⟩
    apply (card_le_card h).trans
    apply card_image_le.trans
    simp [Cell,pow_two]

def RigidSymmetric (m : Model) (p : ∀ n, R F n) :=
  ∃ s, PolynomiallyBounded s ∧ ∀ n, InputBound F n (s n) ∧
    ∃ D : DAG F n, D.Rooted ∧ D.Rigid ∧ D.Kind m ∧ D.SmallOrbits (s n) ∧ D.val D.root = p n

theorem RigidSymmetric.forget {p : ∀ n, R F n} (h : RigidSymmetric m p) : Symmetric m p := by
  obtain ⟨s,sp,b⟩ := h
  refine ⟨s,sp,fun n => ?_⟩
  obtain ⟨D,_,_,h⟩ := (b n).2
  exact ⟨D,h⟩

variable [CharZero F]

theorem rigid_upper {p : R F n} (h : Presented m k p) :
    ∃ D : DAG F n, D.Rooted ∧ D.Rigid ∧ D.Kind m ∧
      D.SmallOrbits (price n (k+1)) ∧ D.val D.root = p := by
  obtain ⟨D,kind,b,eq,r,s,⟨A⟩⟩ := Provides.addressed (presentation_upper h) ()
  exact ⟨Marked.gates D A,Marked.rooted D A r,Marked.rigid D A s,Marked.kind D A kind,
    Marked.small D A b,eq⟩

theorem rigid_characterization (m : Model) (p : ∀ n, R F n) :
    RigidSymmetric m p ↔ Representable m p := by
  refine ⟨fun h => h.forget.representable,?_⟩
  rintro ⟨k,b⟩
  have p₁ := PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
  have p₂ := (PolynomiallyBounded.id.pow 2).add (PolynomiallyBounded.const 1)
  refine ⟨_,(p₁.pow (k+1)).add p₂,fun n => ?_⟩
  obtain ⟨D,r,u,a,s,e⟩ := rigid_upper (b n)
  exact ⟨fun x => (input_bound F n x).trans (Nat.le_add_left ..),D,r,u,a,
    fun g => (s g).trans (Nat.le_add_right ..),e⟩

theorem rigid_iff (m : Model) (p : ∀ n, R F n) :
    RigidSymmetric m p ↔ Symmetric m p :=
  (rigid_characterization m p).trans (characterization m p).symm

end Sym

variable [CharZero F]

theorem Signed.rigid (m : Model) (v : P.Total) (hh : P.WideLists) :
    Sym.RigidSymmetric m P.poly ↔ P.Bounded m :=
  (Sym.rigid_iff m _).trans (Signed.symmetric m v hh)

theorem Signed.rigid_slack (m : Model) {a : ℕ} (ha : 0 < a) (v : P.Margin a) :
    Sym.RigidSymmetric m P.poly ↔ P.Bounded m :=
  (Sym.rigid_iff m _).trans (Signed.symmetric_slack m ha v)

theorem Signed.rigid_positive (m : Model) (nc : ∀ n, NoCancellation (P.c n)) :
    Sym.RigidSymmetric m P.poly ↔ P.Bounded m :=
  (Sym.rigid_iff m _).trans (Signed.symmetric_positive m nc)

theorem Single.rigid (F : Type) [Field F] [CharZero F] (P : ℕ → Pattern) (m : Model) :
    Sym.RigidSymmetric m (fun n => (P n).polynomial F n) ↔ Single.Bounded P m :=
  (Sym.rigid_iff m _).trans (Single.symmetric F P m)

theorem Signed.rigid_ordinary (flats : Flats F) (m : Model) (v : P.Total)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    (Sym.RigidSymmetric m P.poly ↔ P.Easy m) ∧
    (Sym.RigidSymmetric m P.poly ↔ P.BorderEasy m) := by
  have a := Signed.symmetric_ordinary flats m v dp hp
  exact ⟨(Sym.rigid_iff m _).trans a.1,(Sym.rigid_iff m _).trans a.2⟩

end TensorFrontier.Hom
