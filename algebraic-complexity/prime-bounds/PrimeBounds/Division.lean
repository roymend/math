import PrimeBounds.Tests
import PrimeBounds.Projection

/-! # The three parts of a legal cut -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}

theorem no_overlap {i j : Slot k} (h : i ≠ j) : Disjoint (toes i) (toes j) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨(_|a),b⟩ h₁ h₂
  · simp at h₁
  · simp at h₁ h₂
    exact h (h₁.symm.trans h₂)

theorem partition (P : Finset (Slot k)) :
    front Pᶜ = (back P)ᶜ := by
  ext ⟨(_|i),b⟩
  · cases b <;> simp [front,back,initial,terminal]
  · simp [front,back,initial,terminal]

theorem back_after (P : Finset (Slot k)) (i : Slot k) :
    back (insert i P)ᶜ = (toes i ∪ front P)ᶜ := by
  have he : front (insert i P) = toes i ∪ front P := by
    ext e
    simp only [front,feet_insert,Finset.mem_insert,Finset.mem_union]
    tauto
  rw [← he]
  have e := partition (insert i P)ᶜ
  rw [compl_compl] at e
  rw [e,compl_compl]

theorem front_away {P : Finset (Slot k)} {i : Slot k} (h : i ∉ P) :
    Disjoint (toes i) (front P) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨(_|a),b⟩ h₁ h₂
  · simp at h₁
  · simp at h₁
    simp [front,h₁,h,initial] at h₂

theorem separate (P : Finset (Slot k)) (i : Slot k) :
    Separate (front P) (back (insert i P)ᶜ) := by
  intro j a b h
  simp [front,initial] at h
  simp [back,h,terminal]

theorem rest_mass {P : Finset (Slot k)} {i : Vertex k} (h : A i ∉ P) :
    mass (back (insert (A i) P)ᶜ) + delta i = -(mass (front P) + delta i) := by
  rw [back_after,mass_compl,mass_union (front_away h),mass_A]
  abel

def Divides (s t u : Finset (End k)) : Prop := Disjoint s t ∧ u = (s ∪ t)ᶜ

theorem Legal.divides {c : Cut (Slot k)} (h : Legal c) : Divides c.a c.b c.c := by
  rcases c with ⟨i,j⟩|⟨P,(i|j)⟩|P
  · refine ⟨no_overlap h,?_⟩
    simp [Cut.a,Cut.b,Cut.c]
  · simp only [Cut.a,Cut.b,Cut.c,back_after,Divides]
    refine ⟨Finset.disjoint_left.mpr (fun a ha m => (Finset.mem_compl.mp m)
      (Finset.mem_union_left _ ha)),?_⟩
    ext e
    have he : e ∈ toes (A i) → e ∉ front P := fun m => Finset.disjoint_left.mp (front_away h.1) m
    simp only [Finset.mem_union,Finset.mem_compl,A] at he ⊢
    tauto
  · exact False.elim h
  · simp [Divides,Cut.a,Cut.b,Cut.c,← partition]

end Path
end PrimeBounds
