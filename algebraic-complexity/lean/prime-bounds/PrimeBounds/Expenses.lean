import PrimeBounds.AllCuts
import PrimeBounds.Transmission
import PrimeBounds.Menu
import PrimeBounds.Charge
import PrimeBounds.Hinge

/-!
# Summing the cuts

The site broadcast is charged only once. We use exact logarithms
of the cardinalities, including that of the common label bank.
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
variable {L J H : Type} {d : ℕ} [Fintype J] [Fintype L] [Fintype H]

variable [Nonempty L] [Nonempty X] [Nonempty H]
    (P : SpectralPlacementPrices K X) (a : Layout k q X)

theorem cut_cost {s t u : Finset (End k)} (h : Divides s t u)
    (g : Margin P a s t u) {U V W : H → Row (Slot k) L → K}
    (hl : ∀ l, Uses s (U l) ∧ Uses t (V l) ∧ Uses u (W l))
    {R : ℝ} (hR : fee H ≤ R) (hR' : 2*fee L ≤ R) :
    quoteAt P a.site (∑ l, W l * U l * V l) ≤
      (2*width k - gain k)*fee L + 3*(R - 2*fee L) := by
  obtain ⟨x,y,z,hc,hg⟩ := g
  obtain ⟨hs,ht,hu⟩ := h.assigned x y z
  have hb := send P x y z _ hs ht hu hl
  apply le_trans (transfer P _ (assignment s t x y z) _)
  rw [h.mileage]
  have hx := mul_le_mul_of_nonneg_left hR (P.diagonal_nonneg {x,y,z})
  have hy := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hR')
  have hz := mul_le_mul_of_nonneg_right hg (fee_nonneg L)
  linarith

omit [Nonempty L] [Nonempty H] [Nonempty X] in
theorem tip_cost {n : ℕ} (a : Layout k (2*n) X) (hX : CATZero X)
    (hn : 0 < n) (hw : 2*width k ≤ (2:ℝ)^n) :
    P.diagonal (Finset.univ.image a.site) ≤ 3 * Real.sqrt (2*n) + 1 := by
  have ht := spine_bound P hX (q:=2*n) finrank_euclideanSpace_fin (by omega)
    (r:=1) zero_lt_one le_rfl a.site (fun _ => 1) a.tips
  simp only [one_mul,div_one] at ht
  apply ht.trans
  apply (Radius.unit_tips (I:=End k) hn).trans
  rw [ends]
  exact add_le_add le_rfl ((mul_inv_le_iff₀ (by positivity)).mpr (by simpa))

omit [Nonempty L] [Nonempty H] [Nonempty X] in
theorem menu_log (k : ℕ) (hk : 0 < k) {n : ℕ} (hw : 2*width k ≤ (2:ℝ)^n) :
    fee (↥(menu k)) ≤ 4 * n := by
  have hh : 0 < ((menu k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (menu_nonempty k hk)
  have h₁ : width k ≤ (2:ℝ)^n := by linarith [width_pos k]
  have h₂ : ((menu k).card : ℝ) ≤ width k^4 := by
    unfold width
    exact_mod_cast menu_size k
  unfold fee
  rw [Fintype.card_coe]
  apply le_trans (Real.logb_le_logb_of_le (by norm_num) hh (h₂.trans
    (pow_le_pow_left₀ (width_pos k).le h₁ 4)))
  rw [Real.logb_pow,Real.logb_pow]
  norm_num

end Path
end PrimeBounds
