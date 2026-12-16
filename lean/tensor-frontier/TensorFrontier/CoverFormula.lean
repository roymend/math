import TensorFrontier.CoverSum
import TensorFrontier.TypeFormula
import TensorFrontier.ModelComparison

/-!
# Polynomial-size formulas for bounded matching number

The budget is a polynomial in the sum of the two dimensions, with
exponent depending only on the matching bound. Every occurrence of
a subformula is charged anew.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover
open MvPolynomial
variable {G : Pattern} {F X Y A B σ : Type} [Field F] [Fintype X] [Fintype Y]
  {k N n m : ℕ} (P : Pins G) (Z : X → Y → MvPolynomial σ F)

def branchCost (k N : ℕ) :=
  k*(k*2+1) + typeCost N (2^k) (k*2) + 1 + typeCost N (2^k) (k*2) + 1

def budget (k N : ℕ) := 2+3*((N+1)^k*((N+1)^k*(branchCost k N+1)+1)+1)

omit [Fintype X] [Fintype Y] in
theorem build_weights [Fintype B] (x : A ↪ X) (y : B ↪ Y)
    (hy : Fintype.card B ≤ k) (hz : ∀ i j, Build .formula ∅ 1 (Z i j))
    (i : X) (D : Finset B) : Build .formula ∅ (k*2) (weights Z x y i D) := by
  unfold weights
  split
  · exact (Build.nil _).relax (Nat.zero_le _)
  · refine (Build.product (by decide) univ _ (s := 1) ?_).relax ?_
    · intro j _
      split
      · exact hz _ _
      · exact (Build.unit _).relax (Nat.zero_le _)
    · rw [card_univ]
      exact Nat.mul_le_mul_right 2 hy

omit [Fintype X] [Fintype Y] in
theorem build_center (l : P.L.card ≤ k) (r : P.R.card ≤ k)
    (hz : ∀ i j, Build .formula ∅ 1 (Z i j)) (x : ↥P.L ↪ X) (y : ↥P.R ↪ Y) :
    Build .formula ∅ (k*(k*2+1)) (center P Z x y) := by
  unfold center
  refine (Build.product (by decide) univ _ (s := k*2) ?_).relax ?_
  · intro i _
    refine (Build.product (by decide) univ _ (s := 1) ?_).relax ?_
    · intro j _
      split
      · exact hz _ _
      · exact (Build.unit _).relax (Nat.zero_le _)
    · simpa using Nat.mul_le_mul_right 2 r
  · simpa using Nat.mul_le_mul_right (k*2+1) l

theorem build_branch [Infinite F] (l : P.L.card ≤ k) (r : P.R.card ≤ k)
    (a : Fintype.card X ≤ N) (b : Fintype.card Y ≤ N)
    (hz : ∀ i j, Build .formula ∅ 1 (Z i j)) (x : ↥P.L ↪ X) (y : ↥P.R ↪ Y) :
    Build .formula ∅ (branchCost k N) (branch P Z x y) := by
  have hL : Fintype.card (Finset ↥P.L) ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) l
  have hR : Fintype.card (Finset ↥P.R) ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) r
  have L := build_placement (rowType P) _ a hR
    (build_weights Z x y (by simpa using r) hz (k := k))
  have R := build_placement (colType P) _ b hL
    (build_weights (flip Z) y x (by simpa using l) (fun i j => hz j i) (k := k))
  exact Build.mul (by decide) (Build.mul (by decide) (build_center P Z l r hz x y) L) R

theorem num_assignments [Fintype A] (a : Fintype.card X ≤ N)
    (h : Fintype.card A ≤ k) : Fintype.card (A ↪ X) ≤ (N+1)^k := by
  have le := Fintype.card_le_of_injective (fun e : A ↪ X => (e : A → X))
    (fun _ _ p => Function.Embedding.ext (congrFun p))
  rw [Fintype.card_fun] at le
  exact le.trans ((Nat.pow_le_pow_left (a.trans (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) h))

theorem upper [Infinite F] (h : Simple G) (bound : ¬ Matching G k)
    (c : F) (n m : ℕ) (M : Model) :
    M.computes (budget k (n+m)) (C c * poly G F n m) := by
  obtain ⟨P,l,r⟩ := pins bound
  let Z (i : Fin n) (j : Fin m) : MvPolynomial (Fin n × Fin m) F := MvPolynomial.X (i,j)
  have a : Fintype.card (Fin n) ≤ n+m := by simp
  have b : Fintype.card (Fin m) ≤ n+m := by simp
  have L := num_assignments (A := ↥P.L) a (k := k) (by simpa using l.le)
  have R := num_assignments (A := ↥P.R) b (k := k) (by simpa using r.le)
  have step := Build.sum univ _ fun x _ => Build.sum univ _ fun y _ =>
    build_branch P Z l.le r.le a b (fun _ _ => Build.input _) x y
  change M.computes _ (C c * evaluate G Z)
  rw [branches P Z h,mul_comm]
  apply Model.realize
  refine ((step.scale c).asModel M).relax ?_
  rw [card_univ,card_univ]
  gcongr

end TensorFrontier.Hom.Inj.Cover
