import TensorFrontier.DeletionSum
import TensorFrontier.CoverFormula

/-! # Polynomial formula size after bounded deletion -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open Cover MvPolynomial
variable {X Y F σ : Type} [Fintype X] [Fintype Y] [Field F]
  (M : X → Y → Bool) (Z : X → Y → MvPolynomial σ F) (U : Finset X) (V : Finset Y)
  {k N : ℕ}

def rowCost (k N : ℕ) := k*2 + N*2 + 1
def branchCost (k N : ℕ) :=
  k*(k*2+1) + typeCost N (2^k*2) (rowCost k N) + 1 + typeCost N (2^k) (k*2) + 1
def budget (k N : ℕ) := 2+3*((N+1)^k*((N+1)^k*(branchCost k N+1)+1)+1)

omit [Fintype X] in
theorem build_dense (x : ↥U ↪ X) (y : ↥V ↪ Y) (hy : V.card ≤ k) (b : Fintype.card Y ≤ N)
    (hz : ∀ i j, Build .formula ∅ 1 (Z i j)) (i : X) (t) :
    Build .formula ∅ (rowCost k N) (dense Z U V x y i t) := by
  have s := build_weights Z x y (by simpa using hy : Fintype.card ↥V ≤ k) hz i t.1
  have r : Build .formula ∅ (N*2) (fullRow Z V y i t.2) := by
    refine (Build.product (by decide) univ _ (s := 1) ?_).relax ?_
    · intro j _
      split_ifs <;> first | exact hz _ _ | exact (Build.unit _).relax (Nat.zero_le _)
    rw [card_univ]
    exact Nat.mul_le_mul_right 2 b
  exact Build.mul (by decide) s r

omit [Fintype X] [Fintype Y] in
theorem build_middle (l : U.card ≤ k) (r : V.card ≤ k)
    (hz : ∀ i j, Build .formula ∅ 1 (Z i j)) (x : ↥U ↪ X) (y : ↥V ↪ Y) :
    Build .formula ∅ (k*(k*2+1)) (middle M Z U V x y) := by
  refine (Build.product (by decide) univ _ (s := k*2) ?_).relax ?_
  · intro i _
    refine (Build.product (by decide) univ _ (s := 1) ?_).relax ?_
    · intro j _
      split
      · exact hz _ _
      · exact (Build.unit _).relax (Nat.zero_le _)
    · simpa using Nat.mul_le_mul_right 2 r
  simpa using Nat.mul_le_mul_right (k*2+1) l

variable [Infinite F]

theorem build_branch (l : U.card ≤ k) (r : V.card ≤ k)
    (a : Fintype.card X ≤ N) (b : Fintype.card Y ≤ N)
    (hz : ∀ i j, Build .formula ∅ 1 (Z i j)) (x : ↥U ↪ X) (y : ↥V ↪ Y) :
    Build .formula ∅ (branchCost k N) (branch M Z U V x y) := by
  have hL : Fintype.card (Finset ↥U) ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) l
  have hR : Fintype.card (Finset ↥V × Bool) ≤ 2^k*2 := by
    simpa using Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 0 < 2) r)
  have L := build_placement (kind M U V) _ a hR (build_dense Z U V x y r b hz)
  have R := build_placement (neighbors (Function.swap M) V U) _ b hL
    (build_weights (flip Z) y x (by simpa using l) (fun i j => hz j i) (k := k))
  exact Build.mul (by decide) (Build.mul (by decide) (build_middle M Z U V l r hz x y) L) R

theorem row_upper [Fintype σ] (h : RowOnly M U V) (l : U.card ≤ k) (r : V.card ≤ k)
    (a : Fintype.card X ≤ N) (b : Fintype.card Y ≤ N)
    (hz : ∀ i j, Build .formula ∅ 1 (Z i j)) (c : F) (model : Model) :
    model.computes (budget k N) (C c * orbit M (Function.uncurry Z)) := by
  have L := num_assignments (A := ↥U) a (k := k) (by simpa using l)
  have R := num_assignments (A := ↥V) b (k := k) (by simpa using r)
  have t := Build.sum univ _ fun x _ => Build.sum univ _ fun y _ =>
    build_branch M Z U V l r a b hz x y
  rw [expand M Z U V h,mul_comm]
  apply Model.realize
  refine ((t.scale c).asModel model).relax ?_
  rw [card_univ,card_univ]
  gcongr

theorem upper (h : Thin M k) (c : F) (model : Model) :
    model.computes (budget k (Fintype.card X + Fintype.card Y)) (C c * polynomial M F) := by
  let Z (i : X) (j : Y) : MvPolynomial (X × Y) F := MvPolynomial.X (i,j)
  have a : Fintype.card X ≤ Fintype.card X + Fintype.card Y := Nat.le_add_right ..
  have b : Fintype.card Y ≤ Fintype.card X + Fintype.card Y := Nat.le_add_left ..
  obtain ⟨U,V,l,u|v⟩ := h
  · exact row_upper (k := k) M Z U V u (by omega) (by omega) a b (fun _ _ => Build.input _) c model
  change model.computes _ (C c * orbit M (Function.uncurry Z))
  rw [transpose M Z]
  exact row_upper (k := k) (Function.swap M) (flip Z) V U v (by omega) (by omega) b a
    (fun _ _ => Build.input _) c model

end TensorFrontier.Hom.Inj.Saturated
