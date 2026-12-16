import TensorFrontier.SingleRectangles
import TensorFrontier.RectRepair

/-!
# A single homomorphism family at arbitrary aspect ratios

On a noncomparable schedule even one simple pattern per rectangle
distinguishes all three upper bounds under discussion. It has small
rigid circuits, unbounded counting width on binary inputs, and no
bounded-width homomorphism presentation, even on the Boolean cube.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular.OnePattern

open TensorFrontier.Hom.Inj
open TensorFrontier.Hom.Inj.Parity (Row Matrix Letter Palette compatible Correct parity_game
  slide move_twice alphabet unpack zero_test translated impossible unitBit)
variable {k d n m : ℕ}

variable {I F : Type} [Field F] [CharZero F] {n m : I → ℕ}

/-- Agreement on the Boolean cube with some bounded-width presentation. -/
def BooleanSpan (M : Model) (P : Family (F := F) n m) :=
  ∃ Q : Family (F := F) n m, Representable M Q ∧
    ∀ i X, Binary X → read F X (P i) = read F X (Q i)

theorem from_span {P : Family (F := F) n m} {M : Model} (h : BooleanSpan M P) :
    SimpleBounded P := by
  obtain ⟨Q,a,e⟩ := h
  obtain ⟨d,w⟩ := a.width
  exact ⟨d,fun i X Y x y u => (e _ _ x).trans ((w i X Y u).trans (e _ _ y).symm)⟩

theorem single (b : ¬ Comparable n m) (F : Type) [Field F] [CharZero F] :
    let P := exampleFamily n m F
    SmallRigid P ∧ SmallOrbits P ∧ ¬ SimpleBounded P ∧ ¬ Bounded P ∧
      (∀ M, ¬ BooleanSpan M P) ∧ (∀ M, ¬ Representable M P) ∧
      ¬ Separate P ∧ ¬ ∃ k, ∀ i, (complete (size (n i) (m i))).Width .circuit k := by
  let P := exampleFamily n m F
  have s : ¬ SimpleBounded P := fun a => b (necessary a)
  have u : ¬ Bounded P := fun a => s (simple a)
  have h := cheap n m F
  refine ⟨h,h.orbits,s,u,fun _ t => s (from_span t),fun _ t => u t.width,
    fun t => u t.span.width,?_⟩
  rintro ⟨k,t⟩
  apply u
  refine ⟨k+1,fun i X Y e => ?_⟩
  change read F X (hom (complete (size (n i) (m i))) F _ _) =
    read F Y (hom (complete (size (n i) (m i))) F _ _)
  rw [hom_eval,hom_eval,hom_invariant (t i) e]

/-- Counterexample to the implication (5) → (2) of Theorem 6.1 in
arXiv:2502.06740v4 on all pairs. The size bound uses only n+m. -/
theorem all_pairs :
    let n : ℕ × ℕ → ℕ := Prod.fst
    let m : ℕ × ℕ → ℕ := Prod.snd
    let P := exampleFamily n m ℚ
    (∀ i, P i = hom (complete (size (n i) (m i))) ℚ (n i) (m i)) ∧
      SmallRigid P ∧ SmallOrbits P ∧ ¬ SimpleBounded P ∧ ¬ Bounded P ∧
      ¬ BooleanSpan .circuit P ∧ ¬ Representable .circuit P ∧
      ¬ Separate P ∧ ¬ ∃ k, ∀ i, (complete (size (n i) (m i))).Width .circuit k := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := single Biclique.all_pairs ℚ
  exact ⟨fun _ => rfl,a,b,c,d,e .circuit,f .circuit,g,h⟩

end TensorFrontier.Hom.Rectangular.OnePattern
