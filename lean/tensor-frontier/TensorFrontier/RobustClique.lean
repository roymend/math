import TensorFrontier.Density
import TensorFrontier.Components
import TensorFrontier.FlatInput

/-!
# Robust clique exponents for arithmetic circuits

The exponent is uniform over all supports of at least qᴴ words, and
all choices of their nonzero coefficients. We work with approximation
of the pertinent homogeneous component over the algebraic closure.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]
open Placement
variable {a : Fin k → ℕ} {γ b H' C₀ : ℝ}

def Lower (F : Type) [Field F] (k r : ℕ) (h b : ℝ) : Prop :=
  ∃ N, ∀ q ≥ N, ∀ w : Word k q → F, (q:ℝ)^h ≤ (support w).card →
    ∀ s : ℕ, (s:ℝ) ≤ (q:ℝ)^b →
      ¬Model.circuit.border (Fintype.card (Slot k r)) s (polynomial r w)

theorem room (d : ℕ) (hd : 0 < d) (hh : 0 < H') (hb : 0 ≤ b)
    (gap : b < H' / Real.sqrt (8*d)) :
    ∃ γ : ℝ, 0 < γ ∧ 8*d*γ^2 < 1 ∧ b < γ*H' := by
  have pos : 0 < Real.sqrt (8*d) := by positivity
  have lo : b / H' < 1 / Real.sqrt (8*d) := by
    rw [div_lt_div_iff₀ hh pos,one_mul]
    exact (lt_div_iff₀ pos).mp gap
  obtain ⟨γ,hg,lt⟩ := exists_between lo
  have hp : 0 < γ := lt_of_le_of_lt (by positivity) hg
  refine ⟨γ,hp,?_,(div_lt_iff₀ hh).mp hg⟩
  have h := pow_lt_pow_left₀ ((lt_div_iff₀ pos).mp lt) (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm,one_pow] at h
  exact h

/-- Any rate strictly below H/√(8⌈k/r⌉) works in all characteristics. -/
theorem robust (flats : Flats F) (hr : 2 ≤ r) (hk : r ≤ k)
    (hh : 0 < H') (hb : 0 ≤ b) (gap : b < H' / Real.sqrt (8*(k ⌈/⌉ r:ℕ))) :
    Lower F k r H' b := by
  rw [← ceil (by omega) hk] at gap
  obtain ⟨γ,hg,rate,margin⟩ := room _ (Nat.succ_pos _) hh hb gap
  obtain ⟨N,hN⟩ := lower flats.input hr hk hg rate margin hb
  refine ⟨N,?_⟩
  intro q hq w density s hs cost
  let ι := algebraMap F (AlgebraicClosure F)
  apply hN q hq (ι ∘ w) (by rwa [map_support]) s hs
  unfold Budget
  rw [← change_field]
  exact cost

theorem Lower.exact (bound : Lower F k r H' b) :
    ∃ N, ∀ q ≥ N, ∀ w : Word k q → F, (q:ℝ)^H' ≤ (support w).card →
      (q:ℝ)^b < circuitSize (polynomial r w) := by
  obtain ⟨N,hN⟩ := bound
  refine ⟨N,?_⟩
  intro q hq w density
  apply lt_of_not_ge
  intro small
  apply hN q hq w density _ small
  apply Model.computes.border
  exact le_rfl

theorem full_support (flats : Flats F) (hr : 2 ≤ r) (hk : r ≤ k)
    (hb : 0 ≤ b) (gap : b < (k:ℝ) / Real.sqrt (8*(k ⌈/⌉ r:ℕ))) :
    ∃ N, ∀ q ≥ N, ∀ w : Word k q → F, (∀ x, w x ≠ 0) →
      (q:ℝ)^b < circuitSize (polynomial r w) := by
  obtain ⟨N,hN⟩ := (robust flats hr hk (by exact_mod_cast (show 0 < k by omega)) hb gap).exact
  refine ⟨N,fun q hq w live => hN q hq w ?_⟩
  simp [support,live,Word,Real.rpow_natCast]


end TensorFrontier.Robust
