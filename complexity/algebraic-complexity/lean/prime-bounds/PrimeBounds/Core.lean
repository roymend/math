import PrimeBounds.GenericSolve
import PrimeBounds.ProductBound

/-!
# Uniform conclusions before instantiating spectral flats

The root module supplies the existence theorem from OpenAI's proof.
All natural-size thresholds below are independent of the base field.
-/
noncomputable section
namespace PrimeBounds
open Filter Circuit Circuit.Solve Circuit.Squared


/-- The superquadratic function, using base-two logarithms. -/
def solveRate (n : ℕ) : ℝ :=
  (n:ℝ)^2 * Real.logb 2 n /
    (Real.logb 2 (Real.logb 2 n) * Real.sqrt (Real.logb 2 (Real.logb 2 n)))

/-- A single prescribed coordinate. Free scalars include all elements
annihilated by first variations, in particular all p-th powers in
positive characteristic. -/
def SingleCoordinate (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (T : Set (FieldOf K (Fin n))),
    Run (still K (Data (Fin n))) (start K (Data (Fin n))) s T →
    ∀ i, solution K (Fin n) i ∈ T → solveRate n ≤ 10^18 * s

/-- Same conclusion in the usual model with base-field linear gates. -/
def OrdinarySolve (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (T : Set (FieldOf K (Fin n))),
    Run (constants K (Data (Fin n))) (initial (constants K (Data (Fin n)))) s T →
    ∀ i, solution K (Fin n) i ∈ T → solveRate n ≤ 10^18 * s

/-- The characteristic-two scalar contraction. -/
def TwistedTrace (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (s : ℕ) (T : Set (RF K (Letters (Fin n)))),
    Run (constants K (Letters (Fin n))) (initial (constants K (Letters (Fin n)))) s T →
    Squared.trace K (Fin n) ∈ T → (n:ℝ)^(2+1/90000:ℝ) ≤ 3221225472 * s

/-- All entries of the product with the left factor squared entrywise. -/
def TwistedProduct (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (s : ℕ) (T : Set (RF K (Inputs (Fin n)))),
    Run (constants K (Inputs (Fin n))) (initial (constants K (Inputs (Fin n)))) s T →
    (∀ i k, product K i k ∈ T) → (n:ℝ)^(2+1/90000:ℝ) ≤ 3221225472 * s

theorem SingleCoordinate.ordinary {n : ℕ} (h : SingleCoordinate n) : OrdinarySolve n := by
  intro K _ s T r i hi
  obtain ⟨U,r',hu⟩ := r.with_free_constants
  exact h K s U r' i (hu hi)

namespace Core

variable (fl : ∀ (F : Type) [Field F], Flats F)
include fl

theorem solve : ∀ᶠ n : ℕ in atTop, SingleCoordinate n := by
  filter_upwards [Path.Sizes.eventually_large] with n hn K _ s T r i hi
  have h := Path.solve_bound (fl _) (by simpa using hn) r (solves_solution K (Fin n)) i hi
  rw [Fintype.card_fin] at h
  exact h

theorem trace : ∀ᶠ n : ℕ in atTop, TwistedTrace n := by
  filter_upwards [large_sizes,eventually_ge_atTop 1] with n hn hpos K _ _ s T r he
  have : Nonempty (Fin n) := ⟨⟨0,hpos⟩⟩
  have h := trace_bound (fl _) r he
  rw [Fintype.card_fin] at h
  exact hn s (by linarith [sq_nonneg (n:ℝ)])

theorem multiply : ∀ᶠ n : ℕ in atTop, TwistedProduct n := by
  filter_upwards [large_sizes,eventually_ge_atTop 1] with n hn hpos K _ _ s T r he
  have : Nonempty (Fin n) := ⟨⟨0,hpos⟩⟩
  apply hn s
  simpa using product_bound (fl _) r he

end Core
end PrimeBounds
