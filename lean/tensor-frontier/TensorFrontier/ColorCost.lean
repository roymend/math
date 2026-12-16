import TensorFrontier.RainbowProjection
import TensorFrontier.RobustClique

/-!
# The cost of extracting a colored polynomial

For circuits and fixed degree, taking the homogeneous component
costs a constant factor. Keeping this factor linear in the gate
budget preserves the exponent.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP
open scoped Classical BigOperators
namespace TensorFrontier.Rainbow
open Robust

variable {k n r : ℕ} {F : Type} [Field F] {S E : Finset (Fin n)} {c : Fin n → Fin k}
  {x y : Word k n}

open Filter
variable {s D d : ℕ} {b h : ℝ}

theorem transfer {σ τ : Type} [Fintype σ] [Fintype τ] (φ : Projection F σ τ)
    {p : MvPolynomial σ F} (hom : p.IsHomogeneous D)
    (cost : Model.circuit.border D s p) (d : ℕ) :
    Model.circuit.border d (2*(D+1)^2*s) (φ.hom p) := by
  apply DegreeBorderAtMost.projection φ hom cost
  intro g small
  apply Model.computes.project
  exact (circuitSize_homogeneousComponent_le D g).trans
    (Nat.mul_le_mul_left _ (show circuitSize g ≤ s from small))

theorem absorbed {x y : ℝ} (a : ℕ) (lt : x < y) :
    ∀ᶠ n : ℕ in atTop, (a:ℝ)*(n:ℝ)^x ≤ (n:ℝ)^y := by
  have high := (tendsto_rpow_atTop (sub_pos.mpr lt)).comp tendsto_natCast_atTop_atTop
  filter_upwards [high.eventually (eventually_ge_atTop (a:ℝ)),eventually_ge_atTop 1] with n bound hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  change (a:ℝ) ≤ (n:ℝ)^(y-x) at bound
  rw [Real.rpow_sub pos] at bound
  exact (le_div_iff₀ (by positivity)).mp bound

theorem uniform_cost (flats : Flats F) (hr : 2 ≤ r) (hk : r ≤ k) (hb : 0 ≤ b)
    (gap : b < h / Real.sqrt (8*(k ⌈/⌉ r:ℕ))) (A B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Word k n → F,
      (n:ℝ)^h ≤ A * ((support w).card:ℝ) →
      ∀ s : ℕ, (s:ℝ) ≤ (n:ℝ)^b →
        ¬ Model.circuit.border (Fintype.card (Slot k r)) (B*s) (Robust.polynomial r w) := by
  let t := Real.sqrt (8*(k ⌈/⌉ r:ℕ))
  have ht : 0 < t := by
    dsimp [t]
    rw [← Robust.ceil (by omega) hk,Robust.blocks]
    positivity
  obtain ⟨h',lo,hi⟩ := exists_between ((lt_div_iff₀ ht).mp gap)
  obtain ⟨b',lb,ub⟩ := exists_between ((lt_div_iff₀ ht).mpr lo)
  have pos : 0 < h' := lt_of_le_of_lt (by positivity) lo
  obtain ⟨N,hn⟩ := robust flats hr hk pos (hb.trans lb.le) ub
  filter_upwards [eventually_ge_atTop N,absorbed (A+1) hi,absorbed B lb] with n big m l
  intro w density s small
  apply hn n big w
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < ((A+1:ℕ):ℝ))
    apply (m.trans density).trans
    exact mul_le_mul_of_nonneg_right (by push_cast;linarith) (by positivity)
  · rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left small (by positivity)).trans l

def Lower (F : Type) [Field F] (k r A : ℕ) (h b : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ w : Finset (Fin n) → F,
    (n:ℝ)^h ≤ A * ((active k w).card:ℝ) → ∀ s : ℕ, (s:ℝ) ≤ (n:ℝ)^b →
      ¬ Model.circuit.border (k.choose r) s (polynomial k r w)

theorem uncolored (flats : Flats F) (hr : 2 ≤ r) (hk : r ≤ k) (hb : 0 ≤ b)
    (gap : b < h / Real.sqrt (8*(k ⌈/⌉ r:ℕ))) (A : ℕ) :
    Lower F k r A h b := by
  have high := uniform_cost flats hr hk hb gap (A*k^k) (2*(k.choose r+1)^2)
  filter_upwards [high,eventually_ge_atTop k] with n big hn
  intro w retained s small cost
  obtain ⟨c,y⟩ := color (by omega : 0 < k) hn w
  apply big (weights c w) (retained.trans (by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast y) (by positivity))) s small
  have step := transfer (project F r c) (homogeneous k r w) cost (Fintype.card (Slot k r))
  rwa [projection_eq hr hk] at step

end TensorFrontier.Rainbow
