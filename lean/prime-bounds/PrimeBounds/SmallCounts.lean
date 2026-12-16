import PrimeBounds.Mass

/-! # Short vectors in the zero-sum integer lattice -/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit.Solve
variable {k : ℕ}

def squareSum (c : Count k) : ℤ := ∑ i, c i ^ 2

theorem squareSum_nonneg (c : Count k) : 0 ≤ squareSum c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem unit_bound (a : ℤ) : a ≤ a^2 := by
  by_cases h : 1 ≤ a
  · nlinarith
  · exact le_trans (by omega : a ≤ 0) (sq_nonneg a)

theorem squareSum_ge (c : Count k) : |total c| ≤ squareSum c := by
  apply abs_le.mpr
  constructor
  · rw [neg_le,total,← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa using unit_bound (-c i)
  · exact Finset.sum_le_sum fun i _ => unit_bound _

variable {c : Count k}

theorem signs (h : total c = 0) (ne : c ≠ 0) :
    ∃ i j : Vertex k, i ≠ j ∧ 0 < c i ∧ c j < 0 := by
  have pos : ∃ i, 0 < c i := by
    by_contra! hn
    have hh : (∑ i, -c i) = 0 := by rw [Finset.sum_neg_distrib,← total,h,neg_zero]
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => neg_nonneg.mpr (hn i))).mp hh
    exact ne (funext fun i => neg_eq_zero.mp (hm i (Finset.mem_univ i)))
  have neg : ∃ j, c j < 0 := by
    by_contra! hn
    exact ne (funext fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h i
      (Finset.mem_univ i))
  obtain ⟨i,hi⟩ := pos
  obtain ⟨j,hj⟩ := neg
  exact ⟨i,j,fun e => by subst j; omega,hi,hj⟩

theorem remove_pair {i j : Vertex k} (hne : i ≠ j) (hp : 0 < c i) (hn : c j < 0) :
    squareSum (c - (delta i - delta j)) + 2 ≤ squareSum c := by
  have he : total (delta i + delta j) = 2 := by simp
  rw [← he,total,squareSum,squareSum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hi : a = i
  · subst a
    simp [delta,hne]
    nlinarith [show 1 ≤ c i by omega]
  by_cases hj : a = j
  · subst a
    simp [delta,hne.symm]
    nlinarith [show c j ≤ -1 by omega]
  simp [delta,hi,hj]

theorem two_units (h : total c = 0) (ne : c ≠ 0) : 2 ≤ squareSum c := by
  obtain ⟨i,j,d,hp,hn⟩ := signs h ne
  exact le_trans (le_add_of_nonneg_left (squareSum_nonneg _)) (remove_pair d hp hn)

theorem short_count (h : total c = 0) (ne : c ≠ 0) (hc : squareSum c < 4) :
    ∃ i j, i ≠ j ∧ c = delta i - delta j := by
  obtain ⟨i,j,d,hp,hn⟩ := signs h ne
  refine ⟨i,j,d,sub_eq_zero.mp ?_⟩
  by_contra he
  have h' := two_units (c:=c-(delta i-delta j)) (by simp [h]) he
  have := remove_pair d hp hn
  omega

end Path
end PrimeBounds
