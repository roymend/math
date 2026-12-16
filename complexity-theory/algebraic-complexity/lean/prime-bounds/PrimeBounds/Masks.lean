import PrimeBounds.Word

/-! # Leg sets of the three allowed types of cut -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {J L : Type} {d : ℕ}

variable [DecidableEq J]

def toes (i : J) : Finset (Leg J) := {(some i,false), (some i,true)}
def feet (s : Finset J) := s.biUnion toes
def front (s : Finset J) := insert (initial J) (feet s)
def back (s : Finset J) := insert (terminal J) (feet s)

@[simp] theorem slot_toes (i j : J) (b : Bool) :
    (some j,b) ∈ toes i ↔ j = i := by cases b <;> simp [toes]

@[simp] theorem none_toes (i : J) (b : Bool) : (none,b) ∉ toes i := by simp [toes]

@[simp] theorem slot_feet (s : Finset J) (i : J) (b : Bool) :
    (some i,b) ∈ feet s ↔ i ∈ s := by simp [feet]

@[simp] theorem none_feet (s : Finset J) (b : Bool) : (none,b) ∉ feet s := by simp [feet]

@[simp] theorem feet_one (i : J) : feet {i} = toes i := by simp [feet]
@[simp] theorem feet_insert (i : J) (s : Finset J) :
    feet (insert i s) = toes i ∪ feet s := by simp [feet]

def Uses (s : Finset (Leg J)) (f : Row J L → F) : Prop :=
  ∀ r r' : Row J L, (∀ l ∈ s, r l = r' l) → f r = f r'

variable {s t u : Finset (Leg J)} {f g : Row J L → F}

omit [DecidableEq J] [Field F] in
theorem Uses.mono (h : Uses s f) (st : s ⊆ t) : Uses t f :=
  fun r r' e => h r r' fun l hl => e l (st hl)

omit [DecidableEq J] [Field F] in
theorem Uses.const (s : Finset (Leg J)) (a : F) : Uses s (fun _ : Row J L => a) :=
  fun _ _ _ => rfl

omit [DecidableEq J] in
theorem Uses.add (h : Uses s f) (h' : Uses s g) : Uses s (f+g) :=
  fun r r' e => congrArg₂ (·+·) (h r r' e) (h' r r' e)

omit [DecidableEq J] in
theorem Uses.scale (h : Uses s f) (a : F) : Uses s (a • f) :=
  fun r r' e => congrArg (a * ·) (h r r' e)

omit [DecidableEq J] in
theorem Uses.mul (h : Uses s f) (h' : Uses s g) : Uses s (f*g) :=
  fun r r' e => congrArg₂ (·*·) (h r r' e) (h' r r' e)

inductive Cut (J : Type) where
  | pair (i j : J)
  | single (P : Finset J) (i : J)
  | split (P : Finset J)
  deriving DecidableEq

variable [Fintype J]

def Cut.a : Cut J → Finset (Leg J)
  | .pair i _ | .single _ i => toes i
  | .split _ => ∅

def Cut.b : Cut J → Finset (Leg J)
  | .pair _ j => toes j
  | .single P i => back (insert i P)ᶜ
  | .split P => back Pᶜ

def Cut.c : Cut J → Finset (Leg J)
  | .pair i j => (feet {i,j})ᶜ
  | .single P _ | .split P => front P

end Solve
end Circuit
end PrimeBounds
