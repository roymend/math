import TensorFrontier.ThreeSteps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected regular examples in every sufficiently large odd binary degree

For q=2^(2j+1), the graph has q² vertices, degree q-1, and all
nonconstant eigenvalues bounded in absolute value by 1+2^(j+1).
-/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace TensorFrontier.Expanders

variable {V : Type} [Fintype V] {G : SimpleGraph V}

private theorem stays {u : V} {f : V → ℝ}
    (h : ∀ i, G.Reachable u i → f i = 0) :
    ∀ i, G.Reachable u i → B G f i = 0 := by
  intro i hi
  rw [B,h i hi,zero_add,applyA]
  apply sum_eq_zero
  intro j _
  split
  next e => exact h j (hi.trans e.reachable)
  · rfl

theorem walkIdentity.connected [Nonempty V] {c k : ℝ}
    (a : walkIdentity G c k) (p : k ≠ 0) : G.Connected := by
  refine ⟨fun x y => ?_⟩
  by_contra h
  let f (i : V) : ℝ := if i = y then 1 else 0
  have e (i : V) (r : G.Reachable x i) : f i = 0 := by
    have n : i ≠ y := by rintro rfl;exact h r
    simp [f,n]
  have t := stays e
  have r := SimpleGraph.Reachable.refl (G := G) x
  have q := a f x
  rw [stays (stays t) x r,t x r,show ∑ i, f i = 1 by simp [f]] at q
  exact p (by linarith)

namespace Curve

def size (j : ℕ) : ℝ := 2 * (2^j : ℝ)^2
def deg (j : ℕ) : ℝ := size j - 1
def sigma (j : ℕ) : ℝ := 1 + 2 * (2^j : ℝ)

theorem size_eq (j : ℕ) : size j = ↑(2^(2*j+1) : ℕ) := by
  push_cast
  unfold size
  rw [pow_succ (2:ℝ) (2*j),mul_comm 2 j,pow_mul]
  ring

theorem pow_ge_sixteen (j : ℕ) (hj : 4 ≤ j) : 16 ≤ (2:ℝ)^j := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  norm_num at h
  exact h

theorem constants {j : ℕ} (hj : 4 ≤ j) :
    0 < size j - 2 ∧ 0 < deg j ∧ 0 < sigma j ∧ 15*sigma j < deg j ∧
      sigma j/deg j ≤ 3/(2:ℝ)^j := by
  have p := pow_ge_sixteen j hj
  have q : 0 < deg j := by unfold deg size; nlinarith
  refine ⟨?_,q,?_,?_,?_⟩
  · unfold size; nlinarith
  · unfold sigma; positivity
  · unfold sigma deg size
    nlinarith [sq_nonneg ((2:ℝ)^j-16)]
  · rw [div_le_div_iff₀ q (by positivity)]
    unfold deg size sigma
    nlinarith

abbrev binary (j : ℕ) := GaloisField 2 (2*j+1)

abbrev vertex (j : ℕ) := binary j × binary j

noncomputable instance binaryFintype (j : ℕ) : Fintype (binary j) :=
  Fintype.ofFinite _

def exampleGraph (j : ℕ) : SimpleGraph (vertex j) := graph (binary j)

theorem binary_card (j : ℕ) : Fintype.card (binary j) = 2^(2*j+1) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (2*j+1) (by omega)

theorem three (j : ℕ) : walkIdentity (exampleGraph j) (2 * (2:ℝ)^j) (size j-2) := by
  have k := binary_card j
  have p : (Fintype.card (binary j) : ℝ) = size j := by rw [size_eq,k]
  obtain ⟨m,h⟩ := card_odd j
  rw [← p]
  exact walk (cube_permutation (k.trans h)) (by rw [p,size];ring)

theorem family (j : ℕ) (hj : 4 ≤ j) :
    (exampleGraph j).Connected ∧ triangleFree (exampleGraph j) ∧
    regular (exampleGraph j) (deg j) ∧ expansion (exampleGraph j) (sigma j) ∧
    (Fintype.card (vertex j) : ℝ) = size j ^ 2 := by
  refine ⟨(three j).connected (constants hj).1.ne',triangle_free _,?_,
    (three j).expand (by positivity),?_⟩
  · rw [deg,size_eq,← binary_card]
    exact degree
  · rw [Fintype.card_prod,binary_card,size_eq,Nat.cast_mul,sq]

end Curve

end TensorFrontier.Expanders
