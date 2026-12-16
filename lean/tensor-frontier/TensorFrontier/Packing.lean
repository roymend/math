import TensorFrontier.LayoutFlow

/-! # A short eligible assignment from many disjoint subdivisions -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

namespace Net
variable {S : Net} {P : Pattern} {r : P.V → S.Role} {a : S.Act P}

structure Pack (S : Net) (P : Pattern) (L : ℕ) where
  layout : Fin L → Layout S P
  unique : ∀ i j v, 0 < (layout i).degree v → 0 < (layout j).degree v → i = j

namespace Pack
variable {L : ℕ} (W : Pack S P L)

theorem point (v : P.V) : ∑ i, (W.layout i).degree v ≤ 3 := by
  by_cases h : ∃ i, 0 < (W.layout i).degree v
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact (W.layout i).degree_le v
    · intro j _ ne
      exact Nat.eq_zero_of_not_pos fun hj => ne (W.unique j i v hj hi)
  · push Not at h
    have z (i) := Nat.eq_zero_of_le_zero (h i)
    simp [z]

theorem total : ∑ i, (W.layout i).size ≤ 3 * min P.l P.r := by
  rw [mul_min_of_nonneg _ _ (by decide : (0:ℕ) ≤ 3)]
  apply le_min
  · simp_rw [← Layout.left_sum]
    rw [sum_comm]
    exact (sum_le_sum (fun x _ => W.point (.inl x))).trans_eq (by simp [Pattern.l,mul_comm])
  · simp_rw [← Layout.right_sum]
    rw [sum_comm]
    exact (sum_le_sum (fun x _ => W.point (.inr x))).trans_eq (by simp [Pattern.r,mul_comm])

include W in
theorem short {A : ℕ} (pos : 0 < A) (hL : 3*A = L) :
    ∃ B, Eligible S P B ∧ A*B ≤ min P.l P.r := by
  have h : Nonempty (Fin L) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i,_,hi⟩ := univ.exists_min_image (fun i => (W.layout i).size) univ_nonempty
  refine ⟨_,(W.layout i).eligible le_rfl,?_⟩
  have e : L * (W.layout i).size ≤ 3 * min P.l P.r :=
    (show L * _ = ∑ _ : Fin L, (W.layout i).size by simp).trans_le
      ((sum_le_sum hi).trans W.total)
  have f := (congrArg (fun a => a * (W.layout i).size) hL).trans_le e
  simp only [mul_assoc] at f
  omega

end Pack

end Net
end TensorFrontier.Hom
