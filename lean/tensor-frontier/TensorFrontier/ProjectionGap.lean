import TensorFrontier.ProjectionWord
import TensorFrontier.ParityHardness

/-!
# A deterministic reduction from bounded-degree Label Cover

The external promise is Theorem A.8 of Cohen-Addad, Karthik and Lee,
Johnson Coverage Hypothesis, full version, with soundness 1/250000.
We use only the ordinary soundness guarantee. See docs/PARITY.md
for the alphabet and fixed padding convention.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness

abbrev Labels (k : ℕ) := Fin (k+1)
abbrev Data (D k a b c : ℕ) := GameLetter D (Labels k) (Labels k) a b c

def question (D k a b c : ℕ) (u : ℚ) : Problem (Data D k a b c) := fun w h =>
  ∃ (n : ℕ) (G : Game D n (Labels k) (Labels k)) (p : Parameter),
    0 < n ∧ w = G.word a b c p ∧ low p = (u:ℝ)*n ∧ (if h then G.perfect else G.small)

local instance finiteData (D k a b c : ℕ) : Finite (Data D k a b c) :=
  Fintype.finite inferInstance

/-- Bounded Label Cover in the edge-table representation. Only
the fixed block dimensions and the rational header scale vary. -/
def LabelCoverInput := ∃ D k : ℕ,
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ u : ℚ, 0 < u → NPHard (question D k a b c u)

theorem block_pos {r : ℕ} (hr : 0 < r) (ℓ : ℕ) : 0 < block r ℓ := by
  have h := vertices 1 r ℓ
  rw [one_mul] at h
  change 0 < Fintype.card (Batch r ℓ)
  rw [h]
  unfold order
  positivity

theorem amount_pos (X Y : Type) [Fintype X] [Fintype Y] : 0 < amount X Y :=
  Fintype.card_pos (α := Coins X Y)

theorem reduce {D k r ℓ : ℕ} {c : ℚ} (w) (h : Bool)
    (hw : question D k (amount (Labels k) (Labels k)) 4 (block r ℓ)
      (c * (4*r*amount (Labels k) (Labels k))) w h) :
    Bounded.question (bound D (Labels k) (Labels k)) r ℓ c
      (w.map (translateInput (D := D) (X := Labels k) (Y := Labels k) (r := r) (ℓ := ℓ))) h := by
  obtain ⟨n,G,p,hn,rfl,hp,good⟩ := hw
  refine ⟨_,p,G.equations, Nat.mul_pos hn (amount_pos (Labels k) (Labels k)),G.translate r ℓ p,?_,?_⟩
  · rw [hp]
    push_cast
    ring
  cases h
  · exact G.small_fraction good
  · obtain ⟨v,hv⟩ := G.perfect_fraction good
    exact ⟨v,hv.ge⟩

theorem parity (source : LabelCoverInput) : Bounded.HastadInput := by
  obtain ⟨D,k,h⟩ := source
  refine ⟨bound D (Labels k) (Labels k),?_⟩
  intro r hr ℓ c hc
  have pos : 0 < amount (Labels k) (Labels k) := amount_pos _ _
  have base := h _ 4 _ pos (by decide) (block_pos hr ℓ)
    (c * (4*r*amount (Labels k) (Labels k))) (by positivity)
  have : Finite (Bounded.Alphabet (bound D (Labels k) (Labels k)) r ℓ) :=
    Fintype.finite inferInstance
  exact base.map _ (reduce (k := k) (D := D) (r := r) (ℓ := ℓ) (c := c))

theorem numerical (source : LabelCoverInput) (F : Type*) [Field F] (m : Measure) :
    DisjointAnswers (TriangleProblem F m) ∧ NPHard (TriangleProblem F m) ∧
    ∀ g > 0, DisjointAnswers (GirthProblem F m g) ∧ NPHard (GirthProblem F m g) :=
  Bounded.numerical F m (parity source)

end TensorFrontier.Cubic.Parity.Projection
