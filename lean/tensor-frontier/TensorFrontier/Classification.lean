import TensorFrontier.Necessity
import TensorFrontier.ListGrowth

/-!
# The classification of signed homomorphism families

The conclusions cover the simultaneously truncated border, not only
honest circuits. The growth hypothesis on the degree of the *sum*
already forces the required degree bound on every nonzero constituent.
-/
noncomputable section
open Finset OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom
variable {F : Type} [Field F]

open Filter Real
namespace Signed
variable (P : Signed F) {m : Model} {a L n : ℕ}


def Classification (m : Model) :=
  (P.Easy m ↔ P.Bounded m) ∧ (P.BorderEasy m ↔ P.Bounded m)

variable {P} {δ : ℝ}

theorem wide_of_exp (hd : 0 < δ) (half : δ < 1/2)
    (hh : ∀ᶠ n : ℕ in atTop, (P.count n : ℝ) ≤ exp ((n:ℝ)^(1/2-δ))) :
    P.WideLists := by
  obtain ⟨L,hl,h⟩ := bit_budget (r := 1/2-δ) (by linarith) (by linarith)
  exact ⟨L,hl,eventually_atTop.mp ((h.and hh).mono (fun n hs => hs.1 _ hs.2))⟩

theorem wide_of_poly (hp : PolynomiallyBounded P.count) : P.WideLists :=
  wide_of_exp (δ := 1/4) (by norm_num) (by norm_num) (polynomial_exp hp (by norm_num))

theorem margin_of_real (hd : 0 < δ)
    (h : ∀ n i, (↑(max (P.G n i).l (P.G n i).r) : ℝ) ≤ (1-δ)*n) :
    ∃ a, 0 < a ∧ P.Margin a := by
  obtain ⟨a,le⟩ := exists_nat_gt (1/δ)
  have ha : 0 < a := by exact_mod_cast (show (0:ℝ) < a from lt_trans (by positivity) le)
  refine ⟨a,ha,fun n i => ?_⟩
  have t := (div_lt_iff₀ hd).mp le
  have u := mul_le_mul_of_nonneg_left (h n i) (Nat.cast_nonneg a)
  have v := mul_le_mul_of_nonneg_right t.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have z : (a : ℝ)*max ((P.G n i).l : ℝ) (P.G n i).r + n ≤ a*(n:ℝ) := by
    rw [Nat.cast_max] at u
    linarith
  exact_mod_cast z

variable [CharZero F]

/-- Larger signed lists, with no monotonicity in the host parameter. -/
theorem subexponential_lower (eu : State.EuclideanInput F) (ex : Exclusion m)
    (v : P.Total) (hd : 0 < δ) (half : δ < 1/2)
    (hh : ∀ᶠ n : ℕ in atTop, (P.count n : ℝ) ≤ exp ((n:ℝ)^(1/2-δ)))
    (dp : PolynomiallyBounded P.degree) (easy : P.BorderEasy m) :
    P.Bounded m := total_lower eu ex v (wide_of_exp hd half hh) dp easy

/-- Arbitrarily many terms are allowed with fixed fractional room. -/
theorem unlimited_lower (eu : State.EuclideanInput F) (ex : Exclusion m)
    (hd : 0 < δ)
    (h : ∀ n i, (↑(max (P.G n i).l (P.G n i).r) : ℝ) ≤ (1-δ)*n)
    (dp : PolynomiallyBounded P.degree) (easy : P.BorderEasy m) :
    P.Bounded m := by
  obtain ⟨a,ha,v⟩ := margin_of_real hd h
  exact slack_lower eu ex ha v dp easy

/-- The three-way equivalence for polynomial lists at total volume n. -/
theorem classification (eu : State.EuclideanInput F) (ex : Exclusion m)
    (v : P.Total) (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.Classification m := by
  have lo := total_lower eu ex v (wide_of_poly hp) dp
  have hi := fun h : P.Bounded m => h.upper v.fit dp hp
  exact ⟨⟨fun h => lo h.border,hi⟩,⟨lo,fun h => (hi h).border⟩⟩

/-- The same conclusion at fixed fractional side slack. -/
theorem classification_slack (eu : State.EuclideanInput F) (ex : Exclusion m)
    (hd : 0 < δ)
    (h : ∀ n i, (↑(max (P.G n i).l (P.G n i).r) : ℝ) ≤ (1-δ)*n)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.Classification m := by
  obtain ⟨a,ha,v⟩ := margin_of_real hd h
  have lo := slack_lower eu ex ha v dp
  have hi := fun h : P.Bounded m => h.upper (v.fit ha) dp hp
  exact ⟨⟨fun h => lo h.border,hi⟩,⟨lo,fun h => (hi h).border⟩⟩

/-- The intended unbounded-treewidth question of Dwivedi, Pago and
Seppelt. The order bound is per pattern. Patterns are reduced first. -/
theorem no_VP (eu : State.EuclideanInput F) (grid : GridTheorem)
    (v : P.Total) (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count)
    (wide : ¬P.Bounded .circuit) : ¬P.Easy .circuit ∧ ¬P.BorderEasy .circuit := by
  have h := classification (m := .circuit) eu grid v dp hp
  exact ⟨fun e => wide (h.1.mp e),fun e => wide (h.2.mp e)⟩

end Signed
end TensorFrontier.Hom
