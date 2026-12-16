import TensorFrontier.Content
import TensorFrontier.Order5
import TensorFrontier.Order7
import TensorFrontier.Order9
import TensorFrontier.Order11
import TensorFrontier.Order13

/-!
# Tomar's Conjecture 10.3, the metric assertion

There are no external hypotheses. The argument for small orders uses
the exact identities in the Order modules, the case of order 15 uses
two pentagons with multiplicities, and all larger orders use one or
two pentagons. The short-perimeter argument is common to every order.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {P : Seq X} {m : ℕ}

private theorem small (hX : CAT0 X) (h : Cert.Failure P m) (hm : 2 ≤ m) (hu : m < 7) : False := by
  have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl
  · exact Cert.certified hX h Cert.valid2
  · exact Cert.certified hX h Cert.valid3
  · exact Cert.certified hX h Cert.valid4
  · exact Cert.certified hX h Cert.valid5
  · exact Cert.certified hX h Cert.valid6

theorem selection_all (hX : CAT0 X) (h : Period P (2*m+1)) (hm : 2 ≤ m) :
    Selects P m := by
  rcases lt_or_ge m 8 with hl|hl
  · obtain ⟨s,r,hr,bd⟩ := h.diameter (by omega)
    rcases le_or_gt (11*dist (P s) (P (s+r))) (5*length P (2*m+1)) with hd|hd
    · by_cases h7 : m = 7
      · subst m
        exact fat_seven hX h bd hd
      by_contra hn
      refine small hX ⟨h,no_pivot hX h (by omega) hn,hn,fun i j => ?_⟩ hm (by omega)
      linarith only [hd,bd i j]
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
  exact selection hX h hl

/-- Tomar §10.2, MAX(m). Our conclusion allows any CAT(0) configuration. -/
theorem max_m (hX : CAT0 X) (h : Period P (2*m+1)) (hm : 2 ≤ m) :
    ∃ i < 2*m+1, energy P (2*m+1)/2 + ((m:ℝ)-1)*row P (2*m+1) (P i) ≤
      (m:ℝ)^2*length P (2*m+1) := by
  obtain ⟨j,hj⟩ := selection_all hX h hm
  exact ⟨j%(2*m+1), Nat.mod_lt _ (by omega), by rw [h.reduce]; exact hj⟩

/-- Tomar 10.3 for all odd cycle complements, metric assertion. -/
theorem conjecture_10_3_metric (hX : CAT0 X) (h : Period P (2*m+1)) (hm : 2 ≤ m) :
    edges P (2*m+1) ≤ target m * content P (2*m+1) :=
  bound_of_selection h (by omega) (selection_all hX h hm) (content_bound h (by omega))

end TensorFrontier.Polygon
