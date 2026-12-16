import TensorFrontier.QueryCell
import TensorFrontier.CountQueries

/-!
# The deterministic word map from a bounded-degree projection game
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness
namespace Game

variable {D n r ℓ : ℕ} {X Y : Type} [Fintype X] [Fintype Y] (G : Game D n X Y)

theorem translate (r ℓ : ℕ) (p : Parameter) :
    (G.word (amount X Y) 4 (block r ℓ) p).map
      (translateInput (D := D) (X := X) (Y := Y) (r := r) (ℓ := ℓ)) =
      G.equations.padded r ℓ p := by
  simp only [word, Bounded.padded,List.map_append,List.map_replicate,
    List.map_map,Function.comp_def]
  simp only [read_entry]
  rfl

theorem perfect_fraction (h : G.perfect) :
    ∃ x, G.equations.total x = 999/1000 * ((n*amount X Y:ℕ):ℝ) := by
  obtain ⟨a,b,hab⟩ := G.completeness h
  refine ⟨G.join a b,?_⟩
  rw [count_join,hab,Nat.cast_mul,mul_assoc]

theorem small_fraction [Nonempty X] [Nonempty Y] (h : G.small) (x) :
    G.equations.total x ≤ 501/1000 * ((n*amount X Y:ℕ):ℝ) := by
  rw [G.count x,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (G.soundness h _ _) (by positivity)

end Game

end TensorFrontier.Cubic.Parity.Projection
