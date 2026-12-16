import PrimeBounds.Jet

/-! # The product rule with a linear factor -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {J : Type} [LinearOrder J] [Fintype I]
variable (φ : RF K I →+* F) (d : J → I → F)

theorem one_layer (s : Finset J) (f : Finset J → F)
    (h : ∀ t : Finset J, 2 ≤ t.card → f t = 0) :
    ∑ t ∈ s.powerset, f t = f ∅ + ∑ i ∈ s, f {i} := by
  have hs : insert ∅ (s.image fun i => ({i} : Finset J)) ⊆ s.powerset := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|h'
    · simp
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h'
      simp [hi]
  rw [← Finset.sum_subset hs,Finset.sum_insert (by simp),Finset.sum_image]
  · intro i _ j _ h
    simpa using h
  · intro t ht hn
    apply h
    by_contra! h0
    apply hn
    by_cases he : t.card = 0
    · exact Finset.mem_insert.mpr (.inl (Finset.card_eq_zero.mp he))
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : t.card = 1)
    simp at ht
    simp [ht]

theorem jet_times (s : Finset J) (i : I) (x : RF K I) :
    jet φ d s (input K i * x) = φ (input K i) * jet φ d s x +
      ∑ a ∈ s, d a i * jet φ d (s.erase a) x := by
  rw [jet_mul,one_layer]
  · simp only [jet_empty,Finset.sdiff_empty,jet_letter,Finset.sdiff_singleton_eq_erase]
  · intro t ht
    rw [jet_input φ d ht,zero_mul]

theorem jet_congr {d' : J → I → F} {s : Finset J} (h : ∀ i ∈ s, d i = d' i)
    (x : RF K I) : jet φ d s x = jet φ d' s x := by
  induction s using Finset.induction_on_min generalizing x with
  | empty => simp
  | insert a s ha ih =>
    rw [jet_insert φ d ha,jet_insert φ d' ha,h a (Finset.mem_insert_self ..)]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (ih (fun j hj => h j
      (Finset.mem_insert_of_mem hj)) _)

end Solve
end Circuit
end PrimeBounds
