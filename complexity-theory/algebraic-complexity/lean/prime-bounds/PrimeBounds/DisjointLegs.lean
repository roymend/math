import PrimeBounds.Masks

/-! # Locality of products on disjoint marker sets -/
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

variable {s t : Finset J} {f g : Row J L → F}

omit [Field F] in
theorem pullback (h : Uses (feet s)ᶜ f) (ht : t ⊆ s) : Uses (feet t)ᶜ f := by
  refine h.mono ?_
  rintro ⟨(_|i),b⟩ he
  · simp
  · simp at he ⊢
    exact fun m => he (ht m)

omit [Field F] in
theorem away_left (h : Uses (feet (s \ t)) g) : Uses (feet t)ᶜ g := by
  refine h.mono ?_
  rintro ⟨(_|i),b⟩ he
  · simp at he
  · simp at he ⊢
    exact he.2

omit [Field F] in
theorem away_right (h : Uses (feet t) g) (s : Finset J) : Uses (feet (s \ t))ᶜ g := by
  refine h.mono ?_
  rintro ⟨(_|i),b⟩ he
  · simp at he
  · simp at he
    simp [he]

omit [Field F] in
theorem away_front (h : Uses (front s) f) (ht : t ⊆ sᶜ) : Uses (feet t)ᶜ f := by
  refine h.mono ?_
  rintro ⟨(_|i),b⟩ he
  · simp
  · simp [front,initial] at he
    simp only [Finset.mem_compl,slot_feet]
    exact fun e => Finset.mem_compl.mp (ht e) he

omit [Field F] in
theorem away_back (h : Uses (back (s \ t)) g) : Uses (feet t)ᶜ g := by
  refine h.mono ?_
  rintro ⟨(_|i),b⟩ he
  · simp
  · simp [back,terminal] at he
    simp [he.2]

omit [Fintype J] in
theorem front_extend (h : Uses (front s) f) (i : J) (hg : Uses (toes i) g) :
    Uses (front (insert i s)) (f*g) := by
  apply Uses.mul
  · apply h.mono
    simp only [front,feet_insert]
    exact Finset.insert_subset_insert _ (Finset.subset_union_right)
  · apply hg.mono
    simp only [front,feet_insert]
    exact Finset.subset_union_left.trans (Finset.subset_insert ..)

omit [Fintype J] in
theorem two_marks {s t : Finset J} (h : t ⊆ s) (hs : 2 ≤ s.card)
    (ht : ¬ 2 ≤ t.card) (hu : ¬ 2 ≤ (s \ t).card) :
    ∃ i j, i ≠ j ∧ t = {i} ∧ s \ t = {j} ∧ s = {i,j} := by
  have hh := Finset.card_sdiff_add_card_eq_card h
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (by omega : t.card = 1)
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (by omega : (s \ t).card = 1)
  have m : j ∈ s \ t := hj.symm ▸ Finset.mem_singleton_self _
  refine ⟨i,j,?_,hi,hj,?_⟩
  · have := (Finset.mem_sdiff.mp m).2
    simpa [hi,eq_comm] using this
  · rw [← Finset.union_sdiff_of_subset h,hj,hi]
    simp

end Solve
end Circuit
end PrimeBounds
