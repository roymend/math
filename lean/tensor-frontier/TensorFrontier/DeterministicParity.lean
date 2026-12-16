import TensorFrontier.ParityProgram
import TensorFrontier.CubicHardness

/-!
# A deterministic route to the numerical relative-error guarantee

This shorter alternative uses a six-checker wheel as a hypothesis.
The twelve-checker version in ParityHardness.lean uses the internal
existence proof. Both use the same finite wheel for all inputs at the
chosen occurrence number.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

open Hardness

def Gap {r n : ℕ} (P : Form (Fin n) r) (b : Bool) :=
  if b then ∃ a, (999/1000) * Form.count (Fin n) r ≤ P.satisfied a
  else ∀ a, P.satisfied a ≤ (501/1000) * Form.count (Fin n) r

def Regular (r ℓ : ℕ) (c : ℚ) : Problem (Letter r ℓ) := fun w b =>
  ∃ (n : ℕ) (p : Parameter) (P : Form (Fin n) r), 0 < n ∧
    w = P.word ℓ p ∧ low p = (c:ℝ) * Form.count (Fin n) r ∧ Gap P b

local instance finiteLetter (r ℓ : ℕ) : Finite (Letter r ℓ) := Fintype.finite inferInstance

def ParityHardness (ℓ : ℕ) (c : ℚ) := ∀ R : ℕ, ∃ r ≥ R, 0 < r ∧ NPHard (Regular r ℓ c)

theorem direct {r : ℕ} (hr : 0 < r) (W : Wheel r 6) (w : List (Letter r 6))
    (b : Bool) (hw : Regular r 6 (139002/1000) w b) : Source (w.map (translate W)) b := by
  obtain ⟨n,p,P,hn,rfl,hp,hgap⟩ := hw
  refine ⟨_,p,P.numbered W,?_,P.translated W p,?_⟩
  · rw [vertices]; unfold order; positivity
  obtain ⟨a,best,max⟩ := P.maximum W
  rw [Form.numbered_price,max,hp]
  unfold baseScore
  push_cast
  have size : 0 < Form.count (Fin n) r := by
    rw [Form.count,Fintype.card_fin]; positivity
  cases b
  · change _ ≤ _
    have h : P.satisfied a ≤ _ := hgap a
    linarith only [h]
  · change ratio * _ ≤ _
    obtain ⟨z,hz⟩ := hgap
    unfold ratio
    linarith only [size,best z,hz]

theorem cubic (pcp : ParityHardness 6 (139002/1000)) (wheels : WheelExistence 6) : NPHard Source := by
  obtain ⟨R,avail⟩ := wheels
  obtain ⟨r,big,pos,hard⟩ := pcp R
  obtain ⟨W⟩ := avail r big
  exact hard.map (translate W) (direct pos W)

theorem deterministic (pcp : ParityHardness 6 (139002/1000)) (wheels : WheelExistence 6)
    (F : Type*) [Field F] (m : Measure) :
    DisjointAnswers (TriangleProblem F m) ∧ NPHard (TriangleProblem F m) ∧
    ∀ g > 0, DisjointAnswers (GirthProblem F m g) ∧ NPHard (GirthProblem F m g) := by
  have h := cubic pcp wheels
  exact ⟨triangle_unique _ _, triangle_hard _ _ h, fun g hg =>
    ⟨girth_unique _ _ _,girth_hard _ _ h hg⟩⟩

end TensorFrontier.Cubic.Parity
