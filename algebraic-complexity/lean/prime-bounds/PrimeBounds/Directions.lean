import PrimeBounds.SmallCounts
import PrimeBounds.Spokes

/-!
# The initial Euclidean configuration

The left summand is reserved for a common spine. In the other
summand we use a common axis, a private axis for each vertex, and
the consecutive differences of k+2 axes. The two outside axes
make all the boundary vertices have the same length.
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}

abbrev Axes (k : ℕ) := Unit ⊕ Vertex k ⊕ Fin (k+2)
abbrev Coord (k q : ℕ) := Fin q ⊕ Axes k
abbrev Space (k q : ℕ) := Eu (Coord k q)
def common : Coord k q := .inr (.inl ())
def own (i : Vertex k) : Coord k q := .inr (.inr (.inl i))
def rim (j : Fin (k+2)) : Coord k q := .inr (.inr (.inr j))
def wall (j : Edge k) : Coord k q := rim j.castSucc.succ

def amp : ℝ := 51/100
def rho : ℝ := 1/5
def beta : ℝ := 1399/5000

theorem amp_pos : 0 < amp := by norm_num [amp]
theorem amp_lt : amp < 1 := by norm_num [amp]
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem beta_pos : 0 < beta := by norm_num [beta]

def vertex (q : ℕ) (i : Vertex k) : Space k q :=
  Real.sqrt rho • axis common + Real.sqrt beta • axis (own i) +
    amp • (axis (rim i.succ) - axis (rim i.castSucc))

@[simp] theorem vertex_common (i : Vertex k) : vertex q i common = Real.sqrt rho := by
  simp [vertex,common,own,rim]

@[simp] theorem vertex_own (i j : Vertex k) :
    vertex q i (own j) = if j = i then Real.sqrt beta else 0 := by
  simp [vertex,own,common,rim]

@[simp] theorem vertex_rim (i : Vertex k) (j : Fin (k+2)) :
    vertex q i (rim j) = amp * ((if j = i.succ then 1 else 0) -
      (if j = i.castSucc then 1 else 0)) := by
  simp [vertex,own,common,rim]

theorem rim_wall (i : Vertex k) (j : Edge k) :
    vertex q i (wall j) = amp * ((if j.castSucc = i then 1 else 0) -
      (if j.succ = i then 1 else 0)) := by
  have he : j.castSucc.succ = j.succ.castSucc := rfl
  rw [wall,vertex_rim]
  simp only [Fin.succ_inj]
  simp only [he,Fin.castSucc_inj]

@[simp] theorem wall_left (j : Edge k) : vertex q j.castSucc (wall j) = amp := by
  rw [rim_wall]
  simp [Fin.ext_iff]

@[simp] theorem wall_right (j : Edge k) : vertex q j.succ (wall j) = -amp := by
  rw [rim_wall]
  simp [Fin.ext_iff]

theorem wall_other {i : Vertex k} {j : Edge k} (h : i ≠ j.castSucc) (g : i ≠ j.succ) :
    vertex q i (wall j) = 0 := by
  rw [rim_wall]
  simp [h.symm,g.symm]

theorem dot_vertex (i j : Vertex k) :
    ⟪vertex q i,vertex q j⟫ = rho +
      (if i = j then beta else 0) + amp * (vertex q j (rim i.succ) - vertex q j (rim i.castSucc)) := by
  conv_lhs => arg 2; unfold vertex
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,axis_dot,vertex_common,vertex_own]
  rw [← sq,Real.sq_sqrt rho_pos.le]
  split <;> simp [← sq,Real.sq_sqrt beta_pos.le]

@[simp] theorem norm_vertex (i : Vertex k) : ‖vertex q i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,dot_vertex]
  norm_num [amp,rho,beta,Fin.ext_iff]

theorem vertex_bound {i j : Vertex k} (h : i ≠ j) :
    ⟪vertex q i,vertex q j⟫ ≤ rho := by
  rw [dot_vertex,ite_eq_right h,vertex_rim,vertex_rim]
  simp only [Fin.succ_inj,Fin.castSucc_inj,ite_eq_right h]
  split_ifs <;> norm_num [amp]

@[simp] theorem vertex_neighbors (j : Edge k) :
    ⟪vertex q j.castSucc,vertex q j.succ⟫ = rho - amp^2 := by
  rw [dot_vertex,vertex_rim,vertex_rim]
  norm_num [Fin.ext_iff,amp]
  split_ifs <;> first | omega | ring1

@[simp] theorem spine_vertex (z : Eu (Fin q)) (i : Vertex k) :
    ⟪left (Axes k) z,vertex q i⟫ = 0 := by
  simp [vertex,real_inner_smul_right,inner_add_right,inner_sub_right,common,own,rim]

end Path
end PrimeBounds
