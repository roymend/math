import TensorFrontier.ParitySystem

/-!
# Exact value of the cubic graph for a regular parity system

For m equations the graph has (48+8ℓ)m vertices. Each assignment satisfying
k of them gives a cut of size (66+12ℓ)m + 2k. Every cut can be rounded to
one of this form without decreasing its size.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

namespace Form
variable {X : Type} [Fintype X] {r ℓ : ℕ} (P : Form X r) (W : Wheel r ℓ)

theorem total (a : X → Bool) :
    (∑ q, (58 + 2 * flag (odd (P.input a q)))) + wheelCost ℓ * count X r =
      baseScore ℓ * count X r + 2 * P.satisfied a := by
  simp [baseScore,wheelCost,count,satisfied,sum_add_distrib,← mul_sum]
  ring

theorem lift (a : X → Bool) :
    ∃ c, (P.graph W).value c = baseScore ℓ * count X r + 2 * P.satisfied a := by
  choose u h using fun q => (test_maximum (P.input a q)).2
  refine ⟨Piece.paint u (uniform W a),?_⟩
  rw [price,← P.total (ℓ := ℓ) a]
  exact congrArg (· + wheelCost ℓ * count X r) (sum_congr rfl fun q _ => h q)

theorem round_any (c : Point X r ℓ → Bool) :
    ∃ a, (P.graph W).value c ≤ baseScore ℓ * count X r + 2 * P.satisfied a := by
  let u := fun q v => c (.inl (q,v))
  let l := fun i v => c (.inr (i,v))
  have e : Piece.paint u l = c := by
    funext z; rcases z with ⟨q,v⟩|⟨i,v⟩ <;> rfl
  obtain ⟨a,h⟩ := P.round W u l
  refine ⟨a,?_⟩
  rw [← e,← P.total (ℓ := ℓ) a]
  refine h.trans ?_
  rw [price]
  exact add_le_add_left (sum_le_sum fun q _ => (test_maximum (P.input a q)).1 (u q)) _

theorem maximum :
    ∃ a, (∀ z, P.satisfied z ≤ P.satisfied a) ∧
      (P.graph W).maxCut = baseScore ℓ * count X r + 2 * P.satisfied a := by
  obtain ⟨a,h⟩ := P.round_any W (P.graph W).best
  change (P.graph W).maxCut ≤ _ at h
  have upper (z : X → Bool) : baseScore ℓ * count X r + 2 * P.satisfied z ≤ (P.graph W).maxCut := by
    obtain ⟨c,hc⟩ := P.lift W z
    exact hc.symm.trans_le ((P.graph W).cut_le c)
  exact ⟨a,fun z => by linarith only [upper z,h], le_antisymm h (upper a)⟩

end Form

end TensorFrontier.Cubic.Parity
