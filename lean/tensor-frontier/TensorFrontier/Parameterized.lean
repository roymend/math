import TensorFrontier.Components

/-!
# Fixed-parameter Valiant classes

Bläser and Engels, arXiv:1907.12287v2, Definitions 4.1, 4.7, 4.11,
4.14 and 4.15. Functions of the parameter need not be computable.
Variables are arbitrary finite types. Circuit size counts arithmetic
operations in the exact division-free model.

For a bounded-depth verifier, we use its expression tree. Unfolding
a depth-d circuit of fan-in at most r uses at most (r+2)^(d+1) nodes,
so under the usual polynomial wire budget this preserves polynomial
size. The explicit certificates used below are trees from the outset.
-/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier.Param
open PolynomiallyBounded
variable {F : Type} [Field F] {σ τ : Type} {n k t d s : ℕ}

/-- Polynomial dependence on n with any dependence on k. -/
def FptBound (u : ℕ → ℕ → ℕ) : Prop :=
  ∃ f p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n k, u n k ≤ f k * p n

theorem FptBound.const (c : ℕ) : FptBound (fun _ _ => c) :=
  ⟨fun _ => 1, _, PolynomiallyBounded.const c, by simp⟩

theorem FptBound.sum {u : ℕ → ℕ → ℕ} {p : ℕ → ℕ} (hp : PolynomiallyBounded p)
    (h : ∀ n k, u n k ≤ p (n+k)) : FptBound u := by
  obtain ⟨A,d,b⟩ := hp.exists_global_bound
  refine ⟨fun k => A*(k+1)^d, _, succ.pow d, fun n k => (h n k).trans ((b _).trans ?_)⟩
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

structure Family (F : Type) [Field F] where
  Var : ℕ → Type
  [index : ∀ n, Fintype (Var n)]
  value : ∀ n : ℕ, ℕ → MvPolynomial (Var n) F
  variable_count : PolynomiallyBounded (fun n => Fintype.card (Var n))
  degree : ∃ d : ℕ → ℕ, PolynomiallyBounded d ∧
    ∀ n k, (value n k).totalDegree ≤ d (n+k)

attribute [instance] Family.index

def ByDegree (P : Family F) :=
  ∃ (p : ∀ n, MvPolynomial (P.Var n) F) (t : ℕ → ℕ),
    PolynomiallyBounded (fun n => (p n).totalDegree) ∧
    ∀ n k, homogeneousComponent (t k) (p n) = P.value n k

def VFPT (F : Type) [Field F] : Set (Family F) :=
  {P | FptBound (fun n k => circuitSize (P.value n k))}

def VFPTdeg (F : Type) [Field F] : Set (Family F) := {P ∈ VFPT F | ByDegree P}

/-- Bounds on weft, depth and number of nodes. Each finite sum or product
uses one unit of weft. The binary constructors use none. -/
inductive Expr (F σ : Type) [Field F] : ℕ → ℕ → ℕ → MvPolynomial σ F → Prop
  | var (x : σ) : Expr F σ 0 0 1 (X x)
  | scalar (a : F) : Expr F σ 0 0 1 (C a)
  | add {w d e s r p q} : Expr F σ w d s p → Expr F σ w e r q →
      Expr F σ w (max d e + 1) (s+r+1) (p+q)
  | sub {w d e s r p q} : Expr F σ w d s p → Expr F σ w e r q →
      Expr F σ w (max d e + 1) (s+r+1) (p-q)
  | mul {w d e s r p q} : Expr F σ w d s p → Expr F σ w e r q →
      Expr F σ w (max d e + 1) (s+r+1) (p*q)
  | sum {I : Type} (S : Finset I) {w d s} {p : I → MvPolynomial σ F} :
      (∀ i ∈ S, Expr F σ w d s (p i)) →
      Expr F σ (w+1) (d+1) (S.card*s+1) (∑ i ∈ S, p i)
  | prod {I : Type} (S : Finset I) {w d s} {p : I → MvPolynomial σ F} :
      (∀ i ∈ S, Expr F σ w d s (p i)) →
      Expr F σ (w+1) (d+1) (S.card*s+1) (∏ i ∈ S, p i)
  | relax {w w' d d' s s' p} : Expr F σ w d s p → w ≤ w' → d ≤ d' → s ≤ s' →
      Expr F σ w' d' s' p

structure Test (F : Type) [Field F] (t : ℕ) where
  A : ℕ → Type
  B : ℕ → Type
  [inputs : ∀ n, Fintype (A n)]
  [choices : ∀ n, Fintype (B n)]
  p : ∀ n, MvPolynomial (A n ⊕ B n) F
  first : PolynomiallyBounded (fun n => Fintype.card (A n))
  second : PolynomiallyBounded (fun n => Fintype.card (B n))
  degree : PolynomiallyBounded (fun n => (p n).totalDegree)
  computes : ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n, Expr F (A n ⊕ B n) t d (s n) (p n)

attribute [instance] Test.inputs Test.choices

def bits (F : Type) [Field F] (σ : Type) (S : Finset τ) : σ ⊕ τ → MvPolynomial σ F
  | .inl i => X i
  | .inr j => if j ∈ S then 1 else 0

def Test.weight (G : Test F t) (n k : ℕ) : MvPolynomial (G.A n) F :=
  ∑ S ∈ (univ : Finset (G.B n)).powersetCard k, aeval (bits F (G.A n) S) (G.p n)

/-- The output parameter j is allowed to depend on both n and k. -/
def Sub (P : Family F) (G : Test F t) :=
  ∃ r s l : ℕ → ℕ, PolynomiallyBounded r ∧
  ∃ D C : ℕ → ℕ → ℕ, FptBound D ∧ FptBound C ∧ ∀ n k,
    ∃ (j : ℕ) (y : G.A (r n*s k) → MvPolynomial (P.Var n) F),
      j ≤ l k ∧ (∀ i, (y i).totalDegree ≤ D n k ∧ circuitSize (y i) ≤ C n k) ∧
      aeval y (G.weight (r n*s k) j) = P.value n k

def VW (F : Type) [Field F] (t : ℕ) : Set (Family F) :=
  {P | ∃ G : Test F t, Sub P G}

def VWdeg (F : Type) [Field F] (t : ℕ) : Set (Family F) := {P ∈ VW F t | ByDegree P}

end TensorFrontier.Param
