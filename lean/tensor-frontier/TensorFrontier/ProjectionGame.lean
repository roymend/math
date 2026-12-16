import TensorFrontier.ChooseLabels
import TensorFrontier.TruthTable

/-!
# Label Cover and the four-query test

The bounds are uniform in the graph. The distributions used for decoding
a vertex depend only on that vertex's own table. In particular they are
independent of the choice of an edge incident to the vertex.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

structure Endpoints (D n : ℕ) where
  count : ℕ
  degree : Fin count → Fin D
  slots : Fin n ≃ Σ i, Fin ((degree i).val+1)

def Endpoints.site {D n : ℕ} (S : Endpoints D n) (e : Fin n) := (S.slots e).1

structure Game (D n : ℕ) (X Y : Type) where
  src : Endpoints D n
  dst : Endpoints D n
  map : Fin n → X → Y

namespace Game
variable {D n : ℕ} {X Y : Type} (G : Game D n X Y)

def perfect := ∃ (f : Fin G.src.count → X) (g : Fin G.dst.count → Y),
  ∀ e, G.map e (f (G.src.site e)) = g (G.dst.site e)

def small := ∀ (f : Fin G.src.count → X) (g : Fin G.dst.count → Y),
  (∑ e, win (G.map e) (f (G.src.site e)) (g (G.dst.site e))) ≤ (n:ℝ)/250000

variable [Fintype X] [Fintype Y]

abbrev Target := Fin G.dst.count → Table Y
abbrev Source := Fin G.src.count → Table X

def tested (a : G.Target) (b : G.Source) :=
  ∑ e, rate (G.map e) (a (G.dst.site e)) (b (G.src.site e))

theorem completeness (h : G.perfect) :
    ∃ (a : G.Target) (b : G.Source), G.tested a b = 999/1000 * (n:ℝ) := by
  obtain ⟨f,g,h⟩ := h
  refine ⟨fun v => coordinate (g v),fun v => coordinate (f v),?_⟩
  have e (i) : rate (G.map i) (coordinate (g (G.dst.site i))) (coordinate (f (G.src.site i))) =
      999 / 1000 := by rw [← h i,query_complete]
  unfold tested
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem soundness [Nonempty X] [Nonempty Y] (h : G.small) (a : G.Target) (b : G.Source) :
    G.tested a b ≤ 501/1000 * (n:ℝ) := by
  obtain ⟨f,g,hfg⟩ := pure_labels G.src.site G.dst.site G.map
    (fun u => mixture (b u) spread) (fun v => decoded (a v))
  have c := hfg.trans (h f g)
  have d : 2 * G.tested a b ≤ (n : ℝ) + 500 *
      ∑ e, matchValue (G.map e) (mixture (b (G.src.site e)) spread)
        (decoded (a (G.dst.site e))) := by
    unfold tested
    rw [mul_sum,mul_sum,show (n:ℝ) = ∑ _ : Fin n, (1:ℝ) by simp,← sum_add_distrib]
    exact sum_le_sum fun e _ => query_bound _ _ _
  linarith only [c,d]

end Game

end TensorFrontier.Cubic.Parity.Projection
