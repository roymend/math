import TensorFrontier.ActualDegree
import TensorFrontier.Costs
import TensorFrontier.Fit

/-!
# Families of reduced signed sums

No uniformity, monotonicity or effectiveness hypothesis is imposed on
the list or on its coefficients. Zero sums may be represented by empty
lists. All sizes count field constants as in the arithmetic models.
-/
noncomputable section
open Finset OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom
variable {F : Type} [Field F]


structure Signed (F : Type) [Field F] where
  T : ℕ → Type
  [index : ∀ n, Fintype (T n)]
  G : ∀ n, T n → Pattern
  c : ∀ n, T n → F
  reduced : ∀ n, Reduced (G n)
  nonzero : ∀ n i, c n i ≠ 0

attribute [instance] Signed.index

namespace Signed
variable (P : Signed F) {m : Model} {a L n : ℕ}


def poly (n : ℕ) := source (P.G n) (P.c n) n
def degree (n : ℕ) := (P.poly n).totalDegree
def count (n : ℕ) := Fintype.card (P.T n)
def Fits := ∀ n i, (P.G n i).l ≤ n ∧ (P.G n i).r ≤ n
def Total := ∀ n, Volume (P.G n) n
def Margin (a : ℕ) := ∀ n, Slack (P.G n) n a

def Bounded (m : Model) := ∃ k, ∀ n i, (P.G n i).Width m k
def Easy (m : Model) :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, m.computes (s n) (P.poly n)
def BorderEasy (m : Model) :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, m.through (P.degree n) (s n) (P.poly n)

def Regime (a L n : ℕ) :=
  (a=1 ∧ Volume (P.G n) n ∧ Short (P.count n) L n) ∨ Slack (P.G n) n a

def WideLists :=
  ∃ L ≥ 1, ∃ N, ∀ n ≥ N, Short (P.count n) L n

variable {P}

theorem Easy.border (h : P.Easy m) : P.BorderEasy m := by
  obtain ⟨s,poly,h⟩ := h
  exact ⟨s,poly,fun n => (h n).through _⟩

theorem Total.fit (h : P.Total) : P.Fits := fun n => (h n).fit

theorem Margin.fit (h : P.Margin a) (ha : 0 < a) : P.Fits := fun n => (h n).fit ha

theorem bounded_of_eventually {k N : ℕ}
    (fit : P.Fits) (h : ∀ n ≥ N, ∀ i, (P.G n i).Width m k) : P.Bounded m := by
  refine ⟨max k (2*N),fun n i => ?_⟩
  by_cases big : N ≤ n
  · exact (h n big i).larger (le_max_left ..)
  apply ((P.G n i).trivialWidth m).larger
  rw [Pattern.vertices]
  have := fit n i
  omega

variable [CharZero F]

theorem edge_bound (fit : P.Fits) (n : ℕ) (i : P.T n) :
    (P.G n i).deg ≤ P.degree n :=
  actual_degree (P.reduced n) (P.nonzero n) (fit n) i

theorem Bounded.upper (width : P.Bounded m) (fit : P.Fits)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.Easy m := by
  obtain ⟨k,width⟩ := width
  exact ⟨_,upper_poly hp dp k,fun n => width_upper (width n) (edge_bound fit n) (fit n)⟩

end Signed
end TensorFrontier.Hom
