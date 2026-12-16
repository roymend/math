import TensorFrontier.Signs
import TensorFrontier.Emission

/-! # Surviving events and the wire-translation action -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)


abbrev Choice (P : Pattern) := (P.V → D.Base) × D.S.Act P

def survives (P : Pattern) (k : ℕ) (z : D.Choice P) : Prop :=
  Flow (D.roles z.1) z.2 ∧ steps z.2 = k

abbrev Event (P : Pattern) (k : ℕ) := {z : D.Choice P // D.survives P k z}

abbrev Pool {T : Type} (G : T → Pattern) (k : ℕ) := Σ i, D.Event (G i) k

variable {P : Pattern} {k : ℕ}

def move (g : D.Shifts) (z : D.Event P k) : D.Event P k :=
  ⟨(D.shift g ∘ z.val.1,z.val.2),by
    change Flow (D.roles (D.shift g ∘ z.val.1)) z.val.2 ∧ _
    rw [D.roles_shift]
    exact z.property⟩

def action (g : D.Shifts) (P : Pattern) (k : ℕ) : D.Event P k ≃ D.Event P k :=
  let h (z : D.Event P k) : D.move g (D.move g z) = z := by
    apply Subtype.ext
    exact Prod.ext (funext fun i => D.shift_twice g _) rfl
  ⟨D.move g,D.move g,h,h⟩

variable {T : Type} {G : T → Pattern}

def act (g : D.Shifts) (G : T → Pattern) (k : ℕ) : D.Pool G k ≃ D.Pool G k :=
  Equiv.sigmaCongrRight (fun i => D.action g (G i) k)

def history (z : D.Pool G k) : D.Hist :=
  D.hist z.2.val.1 z.2.val.2

def assignment (z : D.Pool G k) : D.Shifts :=
  D.labels z.2.val.1 z.2.val.2 z.2.property.1

def mult (z : D.Pool G k) := mass (D.roles z.2.val.1)

theorem mult_pos (z : D.Pool G k) : 0 < D.mult z := mass_pos _

theorem act_history (g : D.Shifts) (z : D.Pool G k) :
    D.history (D.act g G k z) = D.history z :=
  D.hist_shift g z.2.val.1 z.2.val.2 z.2.property.1.valid

theorem act_mult (g : D.Shifts) (z : D.Pool G k) :
    D.mult (D.act g G k z) = D.mult z :=
  congrArg mass (D.roles_shift g z.2.val.1)

theorem act_assignment (g : D.Shifts) (z : D.Pool G k) :
    D.assignment (D.act g G k z) = D.assignment z + g := by
  funext e
  exact congrFun (D.values_shift g z.2.val.1 z.2.val.2 z.2.property.1
    (D.move g z.2).property.1) (e,false)

theorem eligible (z : D.Pool G k) {B : ℕ} (h : k ≤ B) :
    Eligible D.S (G z.1) B :=
  ⟨z.2.val.2,D.roles z.2.val.1,z.2.property.2.trans_le h,z.2.property.1⟩

end Kit
end TensorFrontier.Hom
