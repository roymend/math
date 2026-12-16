import TensorFrontier.Thin
import TensorFrontier.Fat

/-!
# Selection for odd cyclic tuples in CAT(0) spaces

For every m ≥ 8, the entire argument in this module and its imports
is internal to Lean. It uses no preprint statements, finite case
certificates, or planar majorization.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {P : Seq X} {m n : ℕ}

theorem Period.diameter (h : Period P n) (hn : 0 < n) :
    ∃ s r, r < n ∧ Bounded P (dist (P s) (P (s+r))) := by
  obtain ⟨⟨i,j⟩,_,hd⟩ := exists_max_image univ
    (fun v : Fin n × Fin n => dist (P v.1.val) (P v.2.val))
    ⟨(⟨0,hn⟩,⟨0,hn⟩),mem_univ _⟩
  have b : Bounded P (dist (P i.val) (P j.val)) := by
    intro k l
    rw [← h.reduce k,← h.reduce l]
    exact hd (⟨k%n,Nat.mod_lt k hn⟩,⟨l%n,Nat.mod_lt l hn⟩) (mem_univ _)
  rcases le_or_gt i.val j.val with a|a
  · refine ⟨i.val,j.val-i.val,by omega,?_⟩
    rwa [Nat.add_sub_of_le a]
  · refine ⟨i.val,j.val+n-i.val,by omega,?_⟩
    rwa [Nat.add_sub_of_le (by omega : i.val ≤ j.val+n),h]

/-- The selection inequality MAX(m), for all orders above the range
previously covered by Tomar's graph bounds. -/
theorem selection (hX : CAT0 X) (h : Period P (2*m+1)) (hm : 8 ≤ m) :
    Selects P m := by
  obtain ⟨s,r,hr,bd⟩ := h.diameter (by omega)
  rcases le_or_gt (11*dist (P s) (P (s+r))) (5*length P (2*m+1)) with hl|hl
  · exact fat hX h hm bd hl
  have h0 : 0 ≤ length P (2*m+1) := sum_nonneg fun _ _ => dist_nonneg
  have hp : 0 < dist (P s) (P (s+r)) := by linarith
  have hr' : 0 < r := by
    by_contra! hn
    simp [show r = 0 by omega] at hp
  apply h.transfer s
  have hb : Bounded (roll P s) (dist (roll P s 0) (roll P s r)) :=
    fun i j => by simpa [roll] using bd (s+i) (s+j)
  apply thin hX (h.rotate s) (by omega) hr' hr (by simpa [roll] using hp) hb
  rw [h.rotation_length]
  simp only [roll,add_zero]
  linarith

theorem selection_label (hX : CAT0 X) (h : Period P (2*m+1)) (hm : 8 ≤ m) :
    ∃ i < 2*m+1, energy P (2*m+1)/2 + ((m:ℝ)-1)*row P (2*m+1) (P i) ≤
      (m:ℝ)^2*length P (2*m+1) := by
  obtain ⟨j,hj⟩ := selection hX h hm
  exact ⟨j%(2*m+1), Nat.mod_lt _ (by omega), by rw [h.reduce]; exact hj⟩

end TensorFrontier.Polygon
