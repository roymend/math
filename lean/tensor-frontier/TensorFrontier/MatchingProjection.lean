import TensorFrontier.CloneReduction
import TensorFrontier.ColorFilter

/-!
# Active colors on both sides

There is one color pair for every ordered pair of positions. We use
a scalar and a set of disabled pairs. The input substitution is affine
in each target table entry and still of degree at most two.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open MvPolynomial

abbrev Label (k q : ℕ) := Fin k × Fin q
abbrev Code (k q : ℕ) := Option (Label k q)
abbrev Pair (k : ℕ) := Fin k × Fin k
abbrev Sq (k : ℕ) := Fintype.card (Pair k)

variable {k q n m : ℕ} {F σ : Type} [Field F]

def pair : Code k q → Code k q → Option (Pair k)
  | some x, some y => some (x.1,y.1)
  | _, _ => none

abbrev Table (k q : ℕ) (σ F : Type) [Field F] := Label k q → Label k q → MvPolynomial σ F

def lookup (T : Table k q σ F) : Code k q → Code k q → MvPolynomial σ F
  | some x, some y => T x y
  | _, _ => 0

def tested (T : Table k q σ F) (W : Finset (Pair k)) (u : F) (x y : Code k q) :=
  1 + if enabled W (pair x y) then C u * lookup T x y else 0

theorem tested_degree (T : Table k q σ F)
    (h : ∀ i j, (T i j).totalDegree ≤ 2) (W : Finset (Pair k)) (u : F) (x y : Code k q) :
    (tested T W u x y).totalDegree ≤ 2 := by
  have v : (lookup T x y).totalDegree ≤ 2 := by
    cases x <;> cases y <;> simp [lookup,h]
  unfold tested
  apply le_trans (totalDegree_add _ _)
  refine max_le (by simp) ?_
  split
  · exact (totalDegree_mul _ _).trans (by simpa using v)
  · simp

variable (G : Pattern)

abbrev Left (k q : ℕ) := G.L → Code k q
abbrev Right (k q : ℕ) := G.R → Code k q

def marks (x : Left G k q) (y : Right G k q) (e : G.E) :=
  pair (x (G.left e)) (y (G.right e))

def entries (T : Table k q σ F) (x : Left G k q) (y : Right G k q) (e : G.E) :=
  lookup T (x (G.left e)) (y (G.right e))

def filtered (T : Table k q σ F) :=
  ∑ x : Left G k q, ∑ y : Right G k q, C (factor F k (Sq k) x * factor F k (Sq k) y) *
    ∑ S : Finset G.E, if colorful (marks G x y) S then ∏ e ∈ S, entries G T x y e else 0

def overhead (k : ℕ) := Fintype.card (Finset (Pair k)) * ((G.deg+1)*cloneCost G (Sq k))

private theorem combine_distribute {I J A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (S : Finset J) (a : I → F) (b : J → F) (c : A → B → F)
    (v : I → J → A → B → MvPolynomial σ F) :
    (∑ x, ∑ y, C (c x y) * ∑ i, C (a i) * ∑ j ∈ S, C (b j) * v i j x y) =
    ∑ i, C (a i) * ∑ j ∈ S, C (b j) * ∑ x, ∑ y, C (c x y) * v i j x y := by
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun x y =>
    ∑ i, ∑ j ∈ S, C (c x y) * (C (a i) * (C (b j) * v i j x y)))]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

set_option maxHeartbeats 550000 in
theorem filter_eq (T : Table k q σ F) (D : Finset F) (c : F → F)
    (hc : ∀ r < G.deg + 1, ∑ t ∈ D, c t * t^r = if r = Sq k then 1 else 0) :
    filtered G T = ∑ W : Finset (Pair k), C ((-1:F)^W.card) *
      ∑ u ∈ D, C (c u) * selected G (Sq k) k (tested T W u) := by
  unfold filtered
  have eq := combine_distribute (A := Left G k q) (B := Right G k q) D
    (fun W : Finset (Pair k) => (-1:F)^W.card) c
    (fun x y => factor F k (Sq k) x * factor F k (Sq k) y)
    (fun W u x y => product (marks G x y) (entries G T x y) W u)
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  exact congrArg (_ * ·) (color_select (marks G x y) (entries G T x y) D c hc).symm

theorem filter_project [CharZero F] (T : Table k q σ F)
    (hz : ∀ i j, (T i j).totalDegree ≤ 2)
    (hl : Sq k ≤ G.l) (hr : Sq k ≤ G.r)
    (a : G.l + Sq k * Fintype.card (Label k q) ≤ n)
    (b : G.r + Sq k * Fintype.card (Label k q) ≤ m) :
    Quadratic (overhead G k) (poly G F n m) (filtered G T) := by
  obtain ⟨D,c,hD,hc⟩ := samples (F := F) (G.deg+1) (Sq k)
  refine Quadratic.combine (N := (G.deg+1)*cloneCost G (Sq k)) univ
    (fun W : Finset (Pair k) => (-1) ^ W.card)
    (fun W => ∑ u ∈ D, C (c u) * selected G (Sq k) k (tested T W u))
    (fun W _ => ?_) ?_ (by simp [overhead])
  · exact Quadratic.combine D c (fun u => selected G (Sq k) k (tested T W u))
      (fun u _ => clone_transfer G _ (tested_degree T hz W u) hl hr a b) rfl
      (by rw [hD])
  · exact filter_eq G T D c hc

end TensorFrontier.Hom.Inj
