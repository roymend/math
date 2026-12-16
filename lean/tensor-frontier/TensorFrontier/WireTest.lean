import TensorFrontier.LargeSlot

/-!
# Local equality tests in the r-tables

Every slot checks the wires for which it sees both endpoints. It also
returns the labels of the legs it owns. Each surviving tuple receives
the product of scalar tags indexed by its original table entries.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]

namespace WireTest
variable {E : Type} {v : E × Bool → Fin k} {o : E × Bool → Slot k r}
  {read : E × Bool → Fin q → Fin t} {w : Word k q → K}


def Pass (v : E × Bool → Fin k) (o : E × Bool → Slot k r)
    (read : E × Bool → Fin q → Fin t) (h : Slot k r) (z : Entry h q)
    (y : E × Bool → Fin t) : Prop :=
  (∀ i, o i = h → ∀ hi : v i ∈ h.val, read i (z ⟨v i,hi⟩) = y i) ∧
  ∀ e, ∀ hi : v (e,false) ∈ h.val, ∀ hj : v (e,true) ∈ h.val,
    read (e,false) (z ⟨_,hi⟩) = read (e,true) (z ⟨_,hj⟩)

def Diagonal (y : E × Bool → Fin t) := ∀ e, y (e,false) = y (e,true)

def Match (v : E × Bool → Fin k) (read : E × Bool → Fin q → Fin t)
    (x : Word k q) (y : E × Bool → Fin t) := Diagonal y ∧ ∀ i, read i (x (v i)) = y i

theorem correct (hr : 2 ≤ r) (hk : r ≤ k) (good : ∀ i, v i ∈ (o i).val)
    (x : Word k q) (y : E × Bool → Fin t) :
    (∀ h, Pass v o read h (restrictTo x h) y) ↔ Match v read x y := by
  constructor
  · intro all
    have hi : ∀ i, read i (x (v i)) = y i := fun i => (all (o i)).1 i rfl (good i)
    refine ⟨fun e => ?_,hi⟩
    obtain ⟨h,hl,hr'⟩ := pair hr hk (v (e,false)) (v (e,true))
    rw [← hi,← hi]
    exact (all h).2 e hl hr'
  rintro ⟨diag,each⟩ h
  exact ⟨fun i _ _ => each i,fun e _ _ =>
    (each (e,false)).trans ((diag e).trans (each (e,true)).symm)⟩

def specialize (v : E × Bool → Fin k) (o : E × Bool → Slot k r)
    (read : E × Bool → Fin q → Fin t) (tags : Variable k r q → K) :
    Tables K (Variable k r q) o t where
  slot := Sigma.fst
  entry z y := if Pass v o read z.1 z.2 y then tags z else 0
  reads := by
    intro z x y eq
    have iff : Pass v o read z.1 z.2 x ↔ Pass v o read z.1 z.2 y := by
      constructor
      · rintro ⟨h,l⟩
        exact ⟨fun i hi g => (h i hi g).trans (eq i (mem_singleton.mpr hi)),l⟩
      rintro ⟨h,l⟩
      exact ⟨fun i hi g => (h i hi g).trans (eq i (mem_singleton.mpr hi)).symm,l⟩
    simp only [iff]

def fiber (v : E × Bool → Fin k) (read : E × Bool → Fin q → Fin t)
    (w : Word k q → K) (y : E × Bool → Fin t) (x : Word k q) : K :=
  if Match v read x y then w x else 0

theorem evaluate (hr : 2 ≤ r) (hk : r ≤ k) (good : ∀ i, v i ∈ (o i).val)
    (tags : Variable k r q → K) (y : E × Bool → Fin t) :
    (specialize v o read tags).part univ (polynomial r w) y =
      eval tags (polynomial r (fiber v read w y)) := by
  rw [components w _ (fun _ => rfl)]
  conv_rhs => rw [polynomial,map_sum]
  apply sum_congr rfl
  intro x _
  simp only [specialize,prod_ite_zero,mem_univ,forall_true_left,correct hr hk good,
    map_mul,eval_C,map_prod,eval_X,fiber]
  split <;> simp

end WireTest

end TensorFrontier.Robust
