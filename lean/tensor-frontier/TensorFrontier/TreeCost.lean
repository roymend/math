import TensorFrontier.StepCost

/-! # A formula for bounded treedepth -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

open MvPolynomial
variable {n : ℕ} (K : Type) [Field K]

def nodes (A : Finset P.V) := 2*A.card - 1

theorem nodes_split (ha : A.Nonempty) (hb : B.Nonempty) (cut : Apart A B) :
    nodes A + nodes B + 1 = nodes (A ∪ B) := by
  unfold nodes
  rw [card_union_of_disjoint cut.1]
  have := card_pos.mpr ha
  have := card_pos.mpr hb
  omega

theorem nodes_insert (h : x ∉ A) : nodes A + 1 ≤ nodes (insert x A) := by
  unfold nodes
  rw [card_insert_of_notMem h]
  omega

def depthCost (n d k : ℕ) := (n+1)^k * (d+1)

theorem depth_lower (n d k : ℕ) : d+1 ≤ depthCost n d k :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem depth_root (n d k a b : ℕ) (hk : 0 < k) (h : a+1 ≤ b) :
    n*(a * depthCost n d (k-1) + d + 1) ≤ b * depthCost n d k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let c := depthCost n d k
  have e : depthCost n d (k+1) = (n+1)*c := by unfold c depthCost; ring
  calc
    _ ≤ n * (a*c + c) := Nat.mul_le_mul_left _ (by
      have l : d+1 ≤ c := depth_lower _ _ _
      rw [add_assoc]
      exact Nat.add_le_add_left l _)
    _ = (a+1)*(n*c) := by ring
    _ ≤ _ := by rw [e]; exact Nat.mul_le_mul h (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem formula_upper (h : P.Plan .formula k U) (f : P.V → Fin n) :
    Build .formula ∅ (nodes U * depthCost n P.deg k) (value K U f) := by
  induction h generalizing f with
  | empty => simpa [nodes] using (Build.unit (m := .formula) (∅ : Set (RingOf n K)))
  | @split A B k ok ha hb cut _ _ i j =>
    apply (compute_parts ok cut i j f).relax
    rw [← nodes_split ha hb cut,add_mul,one_mul,add_mul]
    have := depth_lower n P.deg k
    omega
  | @remove x A k no hk _ _ i =>
    exact (compute_root x A no i f).relax
      (depth_root n P.deg k _ _ (hk rfl) (nodes_insert no))

end Pattern
end TensorFrontier.Hom
