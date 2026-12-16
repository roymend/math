import TensorFrontier.RectSimulate
import TensorFrontier.RectConstruction

/-!
# Two exact versions of the rectangular orbit characterization

For arbitrary schedules one can use separate polynomial bounds on
the row and column orbits. The original bound in the sum of the side
lengths is equivalent for every polynomial family on a schedule
exactly when the schedule satisfies Comparable.

Compare Dawar, Pago and Seppelt, arXiv:2502.06740v4, Theorem 1.1.
The counterexample for all pairs appears in RectPresentations.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

variable {I F : Type} [Field F] {n m : I → ℕ}

def RigidOrbits (P : Family (F := F) n m) :=
  ∃ s, Moderate s ∧ ∀ i, ∃ D : Circuit F (Fin (n i)) (Fin (m i)),
    D.val D.root = P i ∧ D.Rigid ∧ D.Orbits (s (n i + m i))

variable {P : Family (F := F) n m}

theorem RigidOrbits.forget (h : RigidOrbits P) : SmallOrbits P := by
  obtain ⟨s,e,g⟩ := h
  refine ⟨s,e,fun i => ?_⟩
  obtain ⟨D,w,_,u⟩ := g i
  exact ⟨D,w,u⟩

theorem SmallRigid.rigidOrbits (h : SmallRigid P) : RigidOrbits P := by
  obtain ⟨s,e,g⟩ := h
  refine ⟨s,e,fun i => ?_⟩
  obtain ⟨D,w,r,u⟩ := g i
  exact ⟨D,w,r,r.orbits u⟩

variable [CharZero F]

theorem Representable.circuits (h : Representable .circuit P) :
    SeparateRigid P ∧ RigidOrbits P := by
  obtain ⟨k,w⟩ := h
  obtain ⟨b,t⟩ := Restriction.upper F k
  have p := (Moderate.id.add (Moderate.const 1)).pow b
  refine ⟨⟨_,p,fun i => ?_⟩,_,p,fun i => ?_⟩
  · obtain ⟨D,e,r,l,_⟩ := t _ _ _ (w i)
    exact ⟨D,e,r,l⟩
  obtain ⟨D,e,r,_,o⟩ := t _ _ _ (w i)
  exact ⟨D,e,r,o⟩

/-- A characterization valid at all aspect ratios. -/
theorem separate_iff (P : Family (F := F) n m) :
    (Separate P ↔ Representable .circuit P) ∧
    (SeparateRigid P ↔ Representable .circuit P) :=
  ⟨⟨Separate.span,fun h => h.circuits.1.forget⟩,fun h => h.forget.span,fun h => h.circuits.1⟩

/-- The global orbit-size characterization on comparable schedules. -/
theorem orbit_iff (c : Comparable n m) (P : Family (F := F) n m) :
    (SmallOrbits P ↔ Representable .circuit P) ∧
    (RigidOrbits P ↔ Representable .circuit P) :=
  ⟨⟨fun h => h.span c,fun h => h.circuits.2.forget⟩,
    fun h => h.forget.span c,fun h => h.circuits.2⟩

/-- Exactly the schedules where the characterization holds for all families. -/
theorem presentation_criterion (n m : I → ℕ) (F : Type) [Field F] [CharZero F] :
    ((∀ P : Family (F := F) n m, SmallOrbits P ↔ Representable .circuit P) ↔ Comparable n m) ∧
    ((∀ P : Family (F := F) n m, RigidOrbits P ↔ Representable .circuit P) ↔ Comparable n m) := by
  have h := Biclique.easy n m F
  exact ⟨⟨fun u => Biclique.necessary n m ((u _).mp h.orbits).width,
    fun c P => (orbit_iff c P).1⟩,fun u => Biclique.necessary n m ((u _).mp h.rigidOrbits).width,
    fun c P => (orbit_iff c P).2⟩

end TensorFrontier.Hom.Rectangular
