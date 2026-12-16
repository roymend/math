import TensorFrontier.CubicCurve

/-!
# A cubic polynomial for the adjacency operator with loops

Change the three steps x,y,z to a=x+y+z and the two offsets
x+a,y+a. The second coordinate is then a³ plus the binary cubic.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Expanders.Curve

variable {K : Type} [Field K] [CharP K 2]

def transform (K : Type) [Field K] : (K × K × K) ≃ (K × K × K) where
  toFun p := (p.1+p.2.1,p.1+p.2.2,p.1+p.2.1+p.2.2)
  invFun p := (p.1+p.2.1-p.2.2,p.2.2-p.2.1,p.2.2-p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem three_steps (x : K × K) (a u v : K) :
    step (step (step x (a+u)) (a+v)) (a+u+v) = (x.1+a,x.2+a^3+u*v*(u+v)) := by
  apply Prod.ext
  · change x.1+(a+u)+(a+v)+(a+u+v) = x.1+a
    calc
      _ = x.1+a+2*(a+u+v) := by ring
      _ = _ := by rw [two,zero_mul,add_zero]
  · change x.2+(a+u)^3+(a+v)^3+(a+u+v)^3 = _
    rw [add_assoc x.2,add_assoc x.2,cube_shift,add_assoc]

variable [Fintype K]

omit [CharP K 2] in
theorem shifted (f : K × K → ℝ) (x : K × K) :
    (∑ a, ∑ z, f (x.1+a,x.2+a^3+z)) = ∑ y, f y := by
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (Equiv.addLeft x.1)
    (fun a => ∑ z, f (a,z))]
  exact sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addLeft (x.2+a^3))
    (fun z => f (x.1+a,z))

theorem three_sum (f : K × K → ℝ) (x : K × K) :
    B (graph K) (B (graph K) (B (graph K) f)) x =
      ∑ a, ∑ u, ∑ v, f (x.1+a,x.2+a^3+u*v*(u+v)) := by
  simp_rw [B_sum]
  let g (p : K × K × K) := f (step (step (step x p.1) p.2.1) p.2.2)
  have h := Equiv.sum_comp (transform K) g
  simp only [Fintype.sum_prod_type,g,transform,Equiv.coe_fn_mk,three_steps] at h
  exact h.symm

theorem walk (hc : Function.Bijective (fun u : K => u^3))
    {c : ℝ} (he : c^2 = 2 * Fintype.card K) :
    walkIdentity (graph K) c (Fintype.card K - 2 : ℝ) := by
  intro f x
  rw [three_sum]
  have p (a : K) : (∑ u, ∑ v, f (x.1+a,x.2+a^3+u*v*(u+v))) =
      2*Fintype.card K*f (step x a) +
        ((Fintype.card K:ℝ)-2)*∑ z, f (x.1+a,x.2+a^3+z) := by
    have q := fibers hc (fun z => f (x.1+a,x.2+a^3+z))
    rw [add_zero] at q
    exact q
  simp_rw [p]
  rw [sum_add_distrib,← mul_sum,← mul_sum,shifted,B_sum,he]

end TensorFrontier.Expanders.Curve
