import PrimeBounds.Masks
/-!
# Collecting a sum by cut and label

For each label, two of its factors are fixed throughout the proof.
Only the factor on the third set of legs can change. Consequently
summing arbitrarily many contributions preserves the label bound.
-/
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
variable [Fintype J] {H : Type} [Fintype H]

variable (C : Finset (Cut J)) (X Y : Cut J → H → Row J L → F)

def charge : Submodule F (Row J L → F) where
  carrier := {f | ∃ Z : Cut J → H → Row J L → F,
    (∀ c ∈ C, ∀ h, Uses c.c (Z c h)) ∧
    f = ∑ c ∈ C, ∑ h, Z c h * X c h * Y c h}
  zero_mem' := by
    refine ⟨0,fun _ _ _ => Uses.const _ 0,?_⟩
    simp
  add_mem' := by
    rintro f g ⟨Z,hZ,rfl⟩ ⟨W,hW,rfl⟩
    refine ⟨Z+W,fun c hc h => (hZ c hc h).add (hW c hc h),?_⟩
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  smul_mem' := by
    rintro a f ⟨Z,hZ,rfl⟩
    refine ⟨a • Z,fun c hc h => (hZ c hc h).scale a,?_⟩
    simp only [Pi.smul_apply,Finset.smul_sum,smul_mul_assoc]

theorem atom {c : Cut J} (hc : c ∈ C) (h : H) {z : Row J L → F} (hz : Uses c.c z) :
    z * X c h * Y c h ∈ charge C X Y := by
  let Z : Cut J → H → Row J L → F := fun b i => if b = c ∧ i = h then z else 0
  refine ⟨Z,?_,?_⟩
  · intro b _ i
    by_cases e : b = c ∧ i = h
    · rcases e with ⟨rfl,rfl⟩
      simpa [Z] using hz
    · simp only [Z,ite_eq_right e]
      exact Uses.const _ 0
  · rw [Finset.sum_eq_single_of_mem _ hc]
    · simp [Z,ite_mul]
    · intro b _ ne
      simp [Z,ne]

def Expansion (f : Row J L → F) : Prop :=
  ∃ X Y Z : Cut J → H → Row J L → F,
    (∀ c ∈ C, ∀ h, Uses c.a (X c h) ∧ Uses c.b (Y c h) ∧ Uses c.c (Z c h)) ∧
    f = ∑ c ∈ C, ∑ h, Z c h * X c h * Y c h

theorem expand {f : Row J L → F}
    (hX : ∀ c ∈ C, ∀ h, Uses c.a (X c h))
    (hY : ∀ c ∈ C, ∀ h, Uses c.b (Y c h))
    (hf : f ∈ charge C X Y) : Expansion (H:=H) C f := by
  obtain ⟨Z,hZ,eq⟩ := hf
  exact ⟨X,Y,Z,fun c hc h => ⟨hX c hc h,hY c hc h,hZ c hc h⟩,eq⟩

end Solve
end Circuit
end PrimeBounds
