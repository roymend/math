import PrimeBounds.Directions
/-! # Integer combinations of the vertex directions -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}

def V (q : ℕ) (c : Count k) : Space k q := ∑ i, (c i : ℝ) • vertex q i

@[simp] theorem V_delta (i : Vertex k) : V q (delta i) = vertex q i := by
  simp [V,delta,Pi.single_apply,ite_smul]

@[simp] theorem V_add (c d : Count k) : V q (c+d) = V q c + V q d := by
  simp [V,add_smul,Finset.sum_add_distrib]

@[simp] theorem V_sub (c d : Count k) : V q (c-d) = V q c - V q d := by
  simp [V,sub_smul,Finset.sum_sub_distrib]

@[simp] theorem V_neg (c : Count k) : V q (-c) = -V q c := by
  simp [V,Finset.sum_neg_distrib]

@[simp] theorem V_vector (e : End k) :
    V q (vector e) = (weight e : ℝ) • vertex q (key e) := by
  simp [vector,V,delta,Pi.single_apply,ite_smul]

theorem V_mass (s : Finset (End k)) :
    V q (mass s) = ∑ e ∈ s, (weight e : ℝ) • vertex q (key e) := by
  induction s using Finset.induction_on with
  | empty => simp [mass,V]
  | insert e s ne ih =>
    rw [show mass (insert e s) = vector e + mass s from Finset.sum_insert ne,
      V_add,V_vector,ih,Finset.sum_insert ne]

theorem component (c : Count k) (a : Coord k q) :
    V q c a = ∑ i, (c i : ℝ) * vertex q i a := by
  rw [← dot_axis,V,sum_inner]
  simp [real_inner_smul_left]

@[simp] theorem V_common (c : Count k) : V q c common = (total c : ℝ)*Real.sqrt rho := by
  rw [component]
  simp [total,Finset.sum_mul]

@[simp] theorem V_own (c : Count k) (i : Vertex k) : V q c (own i) = (c i : ℝ)*Real.sqrt beta := by
  rw [component]
  simp [mul_ite]

def base (c : Count k) : ℝ := rho * (total c : ℝ)^2 + beta * (squareSum c : ℝ)

theorem base_eq (q : ℕ) (c : Count k) :
    base c = (V q c common)^2 + ∑ i, (V q c (own i))^2 := by
  simp only [base,squareSum,Int.cast_sum,Int.cast_pow,V_common,V_own,mul_pow,
    Real.sq_sqrt rho_pos.le,Real.sq_sqrt beta_pos.le,← Finset.sum_mul]
  ring

theorem norm_coords (x : Space k q) :
    ‖x‖ ^ 2 = (∑ j, (x (.inl j))^2) + ((x common)^2 +
      ((∑ i, (x (own i))^2) + ∑ r, (x (rim r))^2)) := by
  simp [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Coord,Axes,common,own,rim]

end Path
end PrimeBounds
