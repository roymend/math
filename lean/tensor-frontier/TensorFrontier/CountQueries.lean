import TensorFrontier.QueryIndex
import TensorFrontier.OccurrenceScore

/-!
# The number of true tests is the sum of the local acceptance rates
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

namespace Game
variable {D n : ℕ} {X Y : Type} [Fintype X] [Fintype Y] (G : Game D n X Y)

def readLeft (u : G.Variables → Bool) : G.Target := fun i x => u (.inl (i,x))

def readRight (u : G.Variables → Bool) : G.Source := fun j x => u (.inr (j,x))

def join (a : G.Target) (b : G.Source) : G.Variables → Bool
  | .inl (i,x) => a i x
  | .inr (j,x) => b j x

theorem assembled (u : G.Variables → Bool) (e : Fin n) (z : Query X Y) :
    u (G.assemble (e,z)).1 =
    readQuery (G.readLeft u (G.dst.site e)) (G.readRight u (G.src.site e)) z := by
  rcases z with ⟨x,t⟩|⟨x,t⟩ <;> rfl

theorem one_equation (u : G.Variables → Bool) (e : Fin n) (q : Coins X Y) :
    G.equations.term u ((unfoldIndex n X Y).symm (e,q)) =
      answer (G.map e) (G.readLeft u (G.dst.site e)) (G.readRight u (G.src.site e)) q := by
  funext i
  rw [← answer_eq,← assembled]
  exact congrArg (fun z => u z.1) (G.at_position e q i)

theorem count (u : G.Variables → Bool) :
    G.equations.total u = G.tested (G.readLeft u) (G.readRight u) * (amount X Y : ℝ) := by
  change (∑ q, flag (odd (G.equations.term u q))) = _
  rw [← Equiv.sum_comp (unfoldIndex n X Y).symm
    (fun q => flag (odd (G.equations.term u q))),Fintype.sum_prod_type,tested,sum_mul]
  apply sum_congr rfl
  intro e _
  simp only [one_equation,rate,Fintype.expect_eq_sum_div_card,amount]
  rw [div_mul_cancel₀ _ (by positivity)]

theorem count_join (a : G.Target) (b : G.Source) :
    G.equations.total (G.join a b) = G.tested a b * (amount X Y : ℝ) :=
  G.count _

end Game

end TensorFrontier.Cubic.Parity.Projection
