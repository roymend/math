import OAI.Hierarchy.CircuitSlotBorder
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Evaluating a table slot on a subset of the physical legs

Retain an auxiliary variable for the slot of every input, even when
the corresponding table is specialized to scalars. At an intermediate
gate we read the squarefree coefficient on any set S of slots. This
keeps the decomposition linear in the number of multiplication gates.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {F K I H σ : Type} [Field F] [Field K] {t s d : ℕ}
  {o : I → H} {U V S T : Finset H} {p q : MvPolynomial σ K}

abbrev Values (K I : Type) (t : ℕ) := (I → Fin t) → K

def Sees (o : I → H) (S : Finset H) (f : Values K I t) :=
  ∀ x y, (∀ i, o i ∈ S → x i = y i) → f x = f y

namespace Sees
variable {f g : Values K I t}

omit [Field K] in
theorem mono (h : Sees o S f) (le : S ⊆ T) : Sees o T f :=
  fun x y e => h x y fun i hi => e i (le hi)

omit [Field K] in
theorem const (a : K) : Sees (t := t) o S (fun _ => a) := fun _ _ _ => rfl

theorem plus (l : Sees o S f) (r : Sees o S g) : Sees o S (f+g) :=
  fun x y e => congrArg₂ (·+·) (l x y e) (r x y e)

theorem minus (l : Sees o S f) (r : Sees o S g) : Sees o S (f-g) :=
  fun x y e => congrArg₂ (·-·) (l x y e) (r x y e)

theorem times (l : Sees o S f) (r : Sees o S g) : Sees o S (f*g) :=
  fun x y e => congrArg₂ (·*·) (l x y e) (r x y e)

theorem sum {J : Type} {a : J → Values K I t} (s : Finset J)
    (h : ∀ j ∈ s, Sees o S (a j)) : Sees o S (∑ j ∈ s, a j) := by
  intro x y e
  rw [Finset.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun i hi => h i hi x y e

end Sees

structure Tables (K σ : Type) [Field K] (o : I → H) (t : ℕ) where
  slot : σ → H
  entry : σ → Values K I t
  reads : ∀ v, Sees o {slot v} (entry v)

namespace Tables
variable (A : Tables K σ o t)

abbrev UnitVar (H : Type) := Σ _ : H, Unit
abbrev point (H : Type) : H → Unit := fun _ => ()

def subst (x : I → Fin t) (v : σ) : MvPolynomial (UnitVar H) K :=
  C (A.entry v x) * X ⟨A.slot v,()⟩

def part (S : Finset H) (p : MvPolynomial σ K) : Values K I t :=
  fun x => slotCoeff (point H) S (aeval (A.subst x) p)

theorem plus (S : Finset H) (p q : MvPolynomial σ K) :
    A.part S (p+q) = A.part S p + A.part S q := by
  ext x
  simp [part,slotCoeff]

theorem minus (S : Finset H) (p q : MvPolynomial σ K) :
    A.part S (p-q) = A.part S p - A.part S q := by
  ext x
  simp only [part,slotCoeff,map_sub,coeff_sub,Pi.sub_apply]

variable [DecidableEq H]

theorem times (S : Finset H) (p q : MvPolynomial σ K) :
    A.part S (p*q) = ∑ U ∈ S.powerset, A.part U p * A.part (S \ U) q := by
  funext x
  simp only [part,map_mul,slotCoeff_mul,Finset.sum_apply,Pi.mul_apply]

theorem input (S : Finset H) (v : σ) :
    A.part S (X v) = if S = {A.slot v} then A.entry v else 0 := by
  have eq : Finsupp.single (⟨A.slot v,()⟩ : UnitVar H) 1 = slotExponent (point H) S ↔
      S = {A.slot v} := by
    rw [← (slotExponent_set_injective (point H)).eq_iff]
    simp [slotExponent,point,eq_comm]
  funext x
  simp only [part,slotCoeff,aeval_X,subst,coeff_C_mul,coeff_X,eq]
  split <;> simp

theorem scalar (S : Finset H) (c : K) :
    A.part S (C c) = if S = ∅ then (fun _ : I → Fin t => c) else 0 := by
  funext x
  rw [part,slotCoeff,aeval_C]
  change (C c).coeff _ = _
  simp only [coeff_C,eq_comm (a := (0 : UnitVar H →₀ ℕ)),slotExponent_eq_zero_iff]
  split <;> rfl

theorem sees (p : MvPolynomial σ K) (S : Finset H) : Sees o S (A.part S p) := by
  induction p using MvPolynomial.induction_on generalizing S with
  | C c => rw [scalar];split
           · exact Sees.const c
           · exact Sees.const 0
  | add p q l r => rw [plus]; exact (l _).plus (r _)
  | mul_X p v h =>
    rw [times]
    apply Sees.sum
    intro U hu
    apply ((h U).mono (mem_powerset.mp hu)).times
    rw [input]
    split
    · next e => exact (A.reads v).mono (e ▸ sdiff_subset)
    · exact Sees.const 0

end Tables

end TensorFrontier.Robust
