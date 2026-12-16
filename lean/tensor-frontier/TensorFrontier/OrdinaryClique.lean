import TensorFrontier.ColorCost
import TensorFrontier.EdgeProjection
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Quantitative lower bounds for uncolored cliques

The support condition allows a fixed constant factor A. Thus h = k
includes every full-support example, even though there are fewer than
n^k unordered k-subsets. The two polynomial conventions differ by
whether selected vertices carry their own variables.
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
variable {b h : ℝ} {A : ℕ}

def VertexLower (F : Type) [Field F] (k A : ℕ) (h b : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ w : Finset (Fin n) → F,
    (n:ℝ)^h ≤ A * ((active k w).card:ℝ) → ∀ s : ℕ, (s:ℝ) ≤ (n:ℝ)^b →
      ¬ Model.circuit.border (Clique.deg k) s (Clique.weighted k w)

theorem vertex_edge (flats : Flats F) (hk : 2 ≤ k) (hb : 0 ≤ b)
    (gap : b < h / Real.sqrt (8*(k ⌈/⌉ 2:ℕ))) (A : ℕ) :
    VertexLower F k A h b := by
  obtain ⟨b',lo,hi⟩ := exists_between gap
  have high := uncolored flats le_rfl hk (hb.trans lo.le) hi A
  filter_upwards [high,absorbed (2*(Clique.deg k+1)^2) lo] with n big budget
  intro w density s size cost
  apply big w density (2*(Clique.deg k+1)^2*s)
  · rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left size (by positivity)).trans budget
  · have step := transfer (forget F n) (Clique.homogeneous w k) cost (k.choose 2)
    rwa [forget_eq] at step

theorem dense {w : Finset (Fin n) → F} (hn : 2*k ≤ n) (live : ∀ S, S.card = k → w S ≠ 0) :
    (n:ℝ)^(k:ℝ) ≤ ↑(2^k * k.factorial : ℕ) * ((active k w).card:ℝ) := by
  have size : (active k w).card = n.choose k := by
    rw [active,filter_true_of_mem (fun _ h => live _ (mem_powersetCard.mp h).2),
      card_powersetCard,card_univ,Fintype.card_fin]
  have h := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp (Nat.pow_le_choose k n)
  rw [size,Real.rpow_natCast]
  push_cast
  calc
    _ ≤ ((2:ℝ)*↑(n+1-k:ℕ))^k :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n ≤ 2*(n+1-k) by omega)) _
    _ = (2:ℝ)^k * (↑(n+1-k:ℕ):ℝ)^k := mul_pow ..
    _ ≤ (2:ℝ)^k * (↑(n.choose k)*↑k.factorial) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem ordinary (flats : Flats F) (hk : 2 ≤ k) (hb : 0 ≤ b)
    (gap : b < (k:ℝ) / Real.sqrt (8*(k ⌈/⌉ 2:ℕ))) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Finset (Fin n) → F, (∀ S, S.card = k → w S ≠ 0) →
      ∀ s : ℕ, (s:ℝ) ≤ (n:ℝ)^b →
       ¬ Model.circuit.border (Clique.deg k) s (Clique.weighted k w) := by
  filter_upwards [vertex_edge flats hk hb gap (2^k * k.factorial),eventually_ge_atTop (2*k)]
    with n big hn
  intro w live
  exact big w (dense hn live)

theorem ordinary_exact (flats : Flats F) (hk : 2 ≤ k) (hb : 0 ≤ b)
    (gap : b < (k:ℝ) / Real.sqrt (8*(k ⌈/⌉ 2:ℕ))) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^b < circuitSize (Clique.poly F n k) := by
  filter_upwards [ordinary flats hk hb gap] with n high
  apply lt_of_not_ge
  intro low
  exact high (fun _ => 1) (fun _ _ => one_ne_zero) _ low
    (Model.computes.border (m := .circuit) le_rfl _)

theorem uniform_exact (flats : Flats F) (hr : 2 ≤ r) (hk : r ≤ k) (hb : 0 ≤ b)
    (gap : b < (k:ℝ) / Real.sqrt (8*(k ⌈/⌉ r:ℕ))) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Finset (Fin n) → F, (∀ S, S.card = k → w S ≠ 0) →
      (n:ℝ)^b < circuitSize (polynomial k r w) := by
  filter_upwards [uncolored flats hr hk hb gap (2^k * k.factorial),eventually_ge_atTop (2*k)]
    with n big hn
  intro w live
  exact lt_of_not_ge fun size =>
    big w (dense hn live) _ size (Model.computes.border (m := .circuit) le_rfl _)

end TensorFrontier.Rainbow
