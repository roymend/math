import TensorFrontier.Clique
import TensorFrontier.Verifiers

/-! # The polynomial-size, depth-five, weft-one clique verifier -/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Clique
variable {F : Type} [Field F] {n k d q : ℕ}
  {S T : Finset (Fin n)} {i j : Fin n}
open Param PolynomiallyBounded
variable {t : ℕ}

abbrev Inputs (n : ℕ) := Var n ⊕ Fin n

def vertex (F : Type) [Field F] (i : Fin n) : MvPolynomial (Inputs n) F :=
  1 - X (.inr i) + X (.inl (.inl i)) * X (.inr i)

def edge (F : Type) [Field F] (z : Fin n × Fin n) : MvPolynomial (Inputs n) F :=
  1 - X (.inr z.1) * X (.inr z.2) +
    X (.inl (.inr z)) * (X (.inr z.1) * X (.inr z.2))

def verifier (F : Type) [Field F] (n : ℕ) :=
  (∏ i : Fin n, vertex F i) * ∏ z ∈ pairs (univ : Finset (Fin n)), edge F z

theorem vertex_tree (F : Type) [Field F] (i : Fin n) :
    Expr F (Inputs n) 0 2 7 (vertex F i) := by
  have u : Expr F (Inputs n) 0 0 1 1 := by simpa using Expr.scalar (σ := Inputs n) (1:F)
  exact (u.sub (Expr.var _)).add ((Expr.var _).mul (Expr.var _))

theorem edge_tree (F : Type) [Field F] (z : Fin n × Fin n) :
    Expr F (Inputs n) 0 3 11 (edge F z) := by
  have u : Expr F (Inputs n) 0 0 1 1 := by simpa using Expr.scalar (σ := Inputs n) (1:F)
  have both := (Expr.var (F := F) (.inr z.1 : Inputs n)).mul (Expr.var (.inr z.2))
  exact (u.sub both).add ((Expr.var _).mul both)

def nodes (n : ℕ) := n*7+1 + (n*n*11+1) + 1

theorem nodes_poly : PolynomiallyBounded nodes := by
  have i := PolynomiallyBounded.id
  exact (((i.mul (const 7)).add (const 1)).add (((i.mul i).mul (const 11)).add (const 1))).add
    (const 1)

theorem verifier_tree (F : Type) [Field F] (n : ℕ) :
    Expr F (Inputs n) 1 5 (nodes n) (verifier F n) := by
  have a := Expr.prod (univ : Finset (Fin n)) (p := vertex F) (fun i _ => vertex_tree F i)
  have b := Expr.prod (pairs (univ : Finset (Fin n))) (p := edge F) (fun z _ => edge_tree F z)
  have l : (pairs (univ : Finset (Fin n))).card ≤ n*n := by
    simpa using card_le_univ (pairs (univ : Finset (Fin n)))
  apply (a.mul b).relax le_rfl (by decide)
  rw [card_univ,Fintype.card_fin,nodes]
  omega

theorem verifier_poly (F : Type) [Field F] :
    PolynomiallyBounded (fun n => (verifier F n).totalDegree) :=
  nodes_poly.of_le fun n => (verifier_tree F n).degree

theorem variable_count : PolynomiallyBounded (fun n => Fintype.card (Var n)) := by
  have i := PolynomiallyBounded.id
  simpa [Var] using i.add (i.mul i)

abbrev test (F : Type) [Field F] : Test F 1 where
  A := Var
  B := Fin
  p := verifier F
  first := variable_count
  second := by simpa using PolynomiallyBounded.id
  degree := verifier_poly F
  computes := ⟨5,_,nodes_poly,verifier_tree F⟩

end TensorFrontier.Clique
