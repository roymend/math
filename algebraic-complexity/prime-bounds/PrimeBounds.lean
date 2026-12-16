import PrimeBounds.Statements
import OAI.Hierarchy.PrimeFlats
import OAI.Hierarchy.PaperBounds

/-!
# Lower bounds for solving and Frobenius-twisted multiplication

The entry points below are unconditional. See `PrimeBounds.Core` for
the statements, including the generic rational inputs and the costs.
For the Euclidean input we use OpenAI's family 379, commit
231fff3d84657fd4e36282e32c099d048bbe6b68, modules
`OAI.Hierarchy.PrimeFlats` and `OAI.Hierarchy.PaperBounds`.
-/
noncomputable section
namespace PrimeBounds
open Filter Circuit Circuit.Solve Circuit.Squared


theorem euclidean (F : Type) [Field F] : Flats F :=
  fun n => OAI.Hierarchy.prime_flats.all_dimensions F n

/-- Proposition 2.3 of the solve paper for every field. Here L is the
alphabet of a leg, H is the label set and width k counts the wires. -/
theorem word_cost {K L H : Type} [Field K] [Fintype L] [Nonempty L] [Fintype H]
    {k h : ℕ} (hk : 0 < k) (hh : 0 < h) (hw : 2 * Path.width k ≤ (2:ℝ)^h)
    {R : ℝ} (hr : 2 * fee L ≤ R) (hc : (Fintype.card H : ℝ) ≤ (2:ℝ)^R)
    (he : Expansion (H:=H) (Path.menu k) (word (Path.order k) K (L:=L))) :
    fee L / (10^10 * Path.width k) ≤
      3*(R-2*fee L) + 4*h*(3*Real.sqrt (2*h)+1) :=
  word_cost_of_flats (euclidean K) hk hh hw hr hc he

/-- The ordered polar estimate, Theorem 2.1 of the twisted-product paper.
The two lists, the polar decomposition and the correction use the same
finite index type R. -/
theorem ordered_polar {K R M : Type} [Field K] [CharP K 2]
    [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
    {U : Four (M × M) → K} {V : Three (M × M) → K}
    (H : Twist.Lists R U) (F : Twist.PolarLabels R U) (G : Twist.Labels R V)
    (he : Twist.cycle = Twist.diag U + V) :
    (2+1/90000) * fee M ≤ fee R + 28 :=
  Twist.polar_log (euclidean K) H F G he

/-- The strong lower bound with free derivative-zero scalars. -/
theorem single_coordinate : ∀ᶠ n : ℕ in atTop, SingleCoordinate n :=
  Core.solve euclidean

/-- All components of any vector satisfying the formal linear equations. -/
theorem dense_solve : ∀ᶠ n : ℕ in atTop, DenseSolve n :=
  dense_of_single single_coordinate

/-- The single-coordinate lower bound with ordinary linear gates. -/
theorem ordinary_solve : ∀ᶠ n : ℕ in atTop, OrdinarySolve n :=
  single_coordinate.mono fun _ => SingleCoordinate.ordinary

/-- A direct superquadratic statement, with the threshold depending only
on the proposed quadratic constant. -/
theorem superquadratic (C : ℝ) : ∀ᶠ n : ℕ in atTop, BeyondQuadratic C n :=
  beyond_quadratic_of_single single_coordinate C

/-- The finite estimate applies to any vector solving the formal system. -/
theorem solve_finite {K N : Type} [Field K] [Fintype N] [DecidableEq N]
    (hn : Path.Sizes.Large (Fintype.card N))
    {s : ℕ} {T : Set (FieldOf K N)}
    (r : Run (still K (Data N)) (start K (Data N)) s T)
    {x : N → FieldOf K N} (hx : Solves x) (i : N) (hi : x i ∈ T) :
    solveRate (Fintype.card N) ≤ 10^18 * s :=
  Path.solve_bound (euclidean _) hn r hx i hi

/-- The twisted scalar trace, over all fields of characteristic two. -/
theorem twisted_trace : ∀ᶠ n : ℕ in atTop, TwistedTrace n :=
  Core.trace euclidean

/-- The twisted matrix product, over all fields of characteristic two. -/
theorem twisted_product : ∀ᶠ n : ℕ in atTop, TwistedProduct n :=
  Core.multiply euclidean

/-- Products with the right factor squared have the same bound by transposition. -/
theorem right_twisted_product : ∀ᶠ n : ℕ in atTop, RightTwistedProduct n :=
  twisted_product.mono fun _ => TwistedProduct.right

section
variable {K M : Type} [Field K] [CharP K 2] [Fintype M] [Nonempty M]

/-- Trace bound at every positive dimension. -/
theorem twisted_trace_finite {s : ℕ} {T : Set (RF K (Letters M))}
    (h : Run (constants K (Letters M)) (initial (constants K (Letters M))) s T)
    (he : Squared.trace K M ∈ T) :
    (Fintype.card M : ℝ)^(2+1/90000:ℝ) ≤ 1610612736 * (s+1 : ℝ) :=
  trace_bound (euclidean _) h he

/-- Matrix product bound at every positive dimension. -/
theorem twisted_product_finite {s : ℕ} {T : Set (RF K (Inputs M))}
    (h : Run (constants K (Inputs M)) (initial (constants K (Inputs M))) s T)
    (he : ∀ i k, product K i k ∈ T) :
    (Fintype.card M : ℝ)^(2+1/90000:ℝ) ≤ 1610612736 * (s+(Fintype.card M : ℝ)^2+1) :=
  product_bound (euclidean _) h he

theorem right_twisted_product_finite {s : ℕ} {T : Set (RF K (Inputs M))}
    (h : Run (constants K (Inputs M)) (initial (constants K (Inputs M))) s T)
    (he : ∀ i k, rightProduct K i k ∈ T) :
    (Fintype.card M : ℝ)^(2+1/90000:ℝ) ≤ 1610612736 * (s+(Fintype.card M : ℝ)^2+1) := by
  obtain ⟨U,r,e⟩ := transpose_run h he
  exact twisted_product_finite r e

end

end PrimeBounds
