import TensorFrontier.SignedLoads
import TensorFrontier.StateLower

/-!
# From slot circuits to a uniform bound for a fixed bundle

Assign one designated slot to each block. All estimates are uniform
in the table sizes, scalar specializations and coefficients.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Robust

namespace Placement
variable {A D H : Type} [Fintype A] [Fintype D] [DecidableEq D]
  {c : ℕ} {a : ℝ}

open OAI OAI.Hierarchy OAI.Computability.VPVNP OAI.Computability.BorderVNP
open State MvPolynomial

variable [Fintype H] [DecidableEq H]

def push (δ : D ↪ H) (w : D → ℝ) (i : H) := ∑ u, if δ u = i then w u else 0

omit [DecidableEq D] [Fintype H] in
theorem pushed (δ : D ↪ H) (w : D → ℝ) (S : Finset H) :
    weight (push δ w) S = ∑ u with δ u ∈ S, w u := by
  unfold weight push
  rw [sum_comm,sum_filter]
  simp

omit [DecidableEq D] [Fintype H] in
theorem at_most (δ : D ↪ H) (w : D → ℝ) (cap : ∀ u, w u ≤ 1/2) (i : H) :
    push δ w i ≤ 1/2 := by
  by_cases e : ∃ u, δ u = i
  · obtain ⟨u,rfl⟩ := e
    simpa [push,δ.injective.eq_iff] using cap u
  push Not at e
  simp [push,e]

abbrev owner (b : A → D) (δ : D ↪ H) (i : Ends A c) := δ (b (tail i))

variable [Nonempty A] [Nonempty D] [DecidableEq A]

theorem demands (h : 2*a^2 < 1) (b : A → D) (δ : D ↪ H) :
    Demands (sites h b c) (owner b δ) (push δ (mass b)) (scale b c a) := by
  intro j i
  exact load h b (j.color ∘ δ) i _ (by simp [pushed,Split.cells])

theorem bundle_price {F : Type} [Field F] (input : EuclideanInput F) (h : 2*a^2 < 1)
    (ha : 0 < a) (hc : 0 < c) {b : A → D} (small : Small b) (δ : D ↪ H) :
    ∃ C : ℝ, ∀ {σ : Type} [Finite σ] {s t : ℕ}
      (Y : Tables (AlgebraicClosure F) σ (owner (c := c) b δ) t)
      (p : MvPolynomial σ (AlgebraicClosure F)), 2 ≤ t →
      FullOn univ (Y.part univ p) →
      coeffVector (Fintype.card H) p ∈ degreeModelClosure
        (fun u f => circuitSize f ≤ u) (Fintype.card H) s →
      scale b c a / 2 * Real.logb 2 t ≤ Real.logb 2 s + C * Real.sqrt (Real.logb 2 t) := by
  have : NeZero c := ⟨hc.ne'⟩
  obtain ⟨P,copy⟩ := input (dim D (Edges A c)) Fintype.card_pos
  let x := sites h b c
  let v := push δ (mass b)
  have total : weight v univ = 1 := by simp [v,pushed,total_mass]
  have cap : ∀ i, v i ≤ 1/2 := at_most δ _ (cap_mass small)
  have pos : 0 < scale b c a := by unfold scale;positivity
  refine ⟨loss P x v,?_⟩
  intro σ _ s t Y p ht full cl
  have h0 : 0 < t := by omega
  have paid := antipodal P copy x (norm_sites h b) (opp_sites h b) h0 _ full
  exact total_price P x (norm_sites h b) (opposite_zero (opp_sites h b)) total
    (demands h b δ) pos ht (full.nonzero h0) paid (Y.closure h0 cap total cl)

end Placement

end TensorFrontier.Robust
