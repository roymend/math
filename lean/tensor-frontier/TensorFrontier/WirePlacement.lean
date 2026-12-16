import TensorFrontier.Antipodal

/-!
# Separating parallel wires

A wire between two distinct blocks has a common component
a(eᵢ − eⱼ) and a private orthogonal coordinate. A wire within a
single block has only a private coordinate. Consequently all ends
are distinct and antipodal at the same time, even for repeated pairs.
-/
noncomputable section
open Finset
open scoped Classical BigOperators RealInnerProductSpace
namespace TensorFrontier.Robust

namespace Placement
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq D]
  {a : ℝ} {u v : D} {e z : E}

abbrev dim (D E : Type) [Fintype D] [Fintype E] := Fintype.card (D ⊕ E)

abbrev axis (D E : Type) [Fintype D] [Fintype E] := Fintype.equivFin (D ⊕ E)
def basis (i : D ⊕ E) : Space (dim D E) :=
  EuclideanSpace.single (axis D E i) 1

def block (E : Type) [Fintype E] (u : D) :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (dim D E) => ℝ) (axis D E (.inl u))

omit [DecidableEq D] in
theorem ordinary (x : Space (dim D E)) :
    ∑ i : D, (block E i x)^2 ≤ ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← (axis D E).sum_comp,Fintype.sum_sum_type]
  apply le_add_of_le_of_nonneg _ (sum_nonneg (fun _ _ => sq_nonneg _))
  apply sum_le_sum
  intro i _
  rw [Real.norm_eq_abs,sq_abs]
  exact le_rfl

omit [DecidableEq D] in
theorem basis_norm (i : D ⊕ E) : ‖basis i‖ = 1 := by simp [basis]

omit [DecidableEq D] in
theorem perp (i j : D ⊕ E) (ne : i ≠ j) : ⟪basis i,basis j⟫ = 0 := by
  rw [basis,basis,EuclideanSpace.inner_single_left]
  simp [ne]

def privateSize (a : ℝ) (u v : D) := if u = v then 1 else Real.sqrt (1-2*a^2)

omit [Fintype D] in
theorem positive (h : 2*a^2 < 1) (u v : D) : 0 < privateSize a u v := by
  unfold privateSize
  split
  · exact one_pos
  · exact Real.sqrt_pos.mpr (by linarith)

def site (a : ℝ) (e : E) (u v : D) : Space (dim D E) :=
  a • (basis (.inl u) - basis (.inl v)) + privateSize a u v • basis (.inr e)

theorem unit (h : 2*a^2 < 1) (e : E) (u v : D) : ‖site a e u v‖ = 1 := by
  by_cases eq : u = v
  · subst v;simp [site,privateSize,basis_norm]
  have l : ⟪basis (Sum.inl u : D ⊕ E),basis (.inr e)⟫ = 0 := perp _ _ (by simp)
  have r : ⟪basis (Sum.inl v : D ⊕ E),basis (.inr e)⟫ = 0 := perp _ _ (by simp)
  have p : ⟪basis (Sum.inl u : D ⊕ E),basis (.inl v)⟫ = 0 := perp _ _ (by simp [eq])
  have sq : ‖site a e u v‖^2 = 1 := by
    rw [site,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,inner_sub_left,l,r,
      norm_smul,norm_smul,mul_pow,mul_pow,norm_sub_sq_real,p]
    simp only [basis_norm,Real.norm_eq_abs,sq_abs,privateSize,ite_eq_right eq,
      Real.sq_sqrt (by linarith : 0 ≤ 1-2*a^2)]
    ring
  nlinarith [norm_nonneg (site a e u v)]

variable [DecidableEq E]

theorem personal (a : ℝ) (e z : E) (u v : D) :
    site a e u v (axis D E (.inr z)) = if z = e then privateSize a u v else 0 := by
  simp [site,basis]

omit [DecidableEq E] in
theorem component (a : ℝ) (e : E) (u v i : D) :
    block E i (site a e u v) = a*((if i=u then 1 else 0) - (if i=v then 1 else 0)) := by
  simp [site,block,basis]

def ends (a : ℝ) (l r : E → D) (p : E × Bool) :=
  if p.2 then -site a p.1 (l p.1) (r p.1) else site a p.1 (l p.1) (r p.1)

theorem distinct (h : 2*a^2 < 1) (l r : E → D) : Function.Injective (ends a l r) := by
  rintro ⟨e,b⟩ ⟨z,c⟩ eq
  have at_e := congrArg (fun x : Space (dim D E) => x (axis D E (.inr e))) eq
  have p := positive h (l e) (r e)
  by_cases same : e = z
  · subst z
    cases b <;> cases c <;> first | rfl | (simp [ends,personal] at at_e;linarith)
  · cases b <;> cases c <;> simp [ends,personal,same,p.ne'] at at_e

def embed (h : 2*a^2 < 1) (l r : E → D) : E × Bool ↪ Space (dim D E) :=
  ⟨ends a l r,distinct h l r⟩

theorem embed_norm (h : 2*a^2 < 1) (l r : E → D) (i) : ‖embed h l r i‖ = 1 := by
  obtain ⟨e,b⟩ := i
  cases b <;> simp [embed,ends,unit h]

end Placement

end TensorFrontier.Robust
