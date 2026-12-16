import TensorFrontier.CubicFibers
import TensorFrontier.ExpanderSDP

/-!
# The binary cubic Cayley graph

The generators (u,u³), u nonzero, give a simple triangle-free graph.
Adding a loop makes the one-step sum an unrestricted sum over the field.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Expanders.Curve

variable {K : Type} [Field K] [CharP K 2]

theorem cancel (a b : K) : a+(a+b) = b := by rw [← add_assoc,twice,zero_add]

theorem cancel_right (a b : K) : a+b+b = a := by rw [add_assoc,twice,add_zero]

theorem skip (a b c : K) : a+b+(b+c) = a+c := by
  rw [← add_assoc,cancel_right]

def graph (K : Type) [Field K] : SimpleGraph (K × K) where
  Adj x y := x.1 ≠ y.1 ∧ (x.1+y.1)^3 = x.2+y.2
  symm := ⟨fun x y h => ⟨Ne.symm h.1,by rw [add_comm y.1,add_comm y.2];exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem triangle_free (K : Type) [Field K] [CharP K 2] [Fintype K] :
    triangleFree (graph K) := by
  intro x y z xy yz xz
  have p := cross (x.1+y.1) (y.1+z.1)
  rw [skip,xy.2,yz.2,xz.2,skip] at p
  exact mul_ne_zero (mul_ne_zero (mt zero_pair.mp xy.1) (mt zero_pair.mp yz.1))
    (mt zero_pair.mp xz.1) (add_left_cancel (p.symm.trans (add_zero _).symm))

def step (x : K × K) (u : K) : K × K := (x.1+u,x.2+u^3)

omit [CharP K 2] in
theorem step_zero (x : K × K) : step x 0 = x := by simp [step]

theorem step_edge (x : K × K) (u : K) (h : u ≠ 0) :
    (graph K).Adj x (step x u) := by
  change x.1 ≠ x.1+u ∧ (x.1+(x.1+u))^3 = x.2+(x.2+u^3)
  exact ⟨fun e => h (add_left_cancel (e.symm.trans (add_zero _).symm)),by rw [cancel,cancel]⟩

variable [Fintype K]

omit [Fintype K] in
private theorem one_step (f : K × K → ℝ) (x y : K × K) :
    (if y = x then f y else 0) + (if (graph K).Adj x y then f y else 0) =
      if (x.1+y.1)^3 = x.2+y.2 then f y else 0 := by
  by_cases e : y = x
  · subst y
    simp [graph,twice]
  by_cases h : x.1 = y.1
  · have k : x.2 + y.2 ≠ 0 := fun t => e (Prod.ext h.symm (zero_pair.mp t).symm)
    simp [e,graph,h,twice,Ne.symm k]
  simp [e,graph,h]

theorem B_sum (f : K × K → ℝ) (x : K × K) :
    B (graph K) f x = ∑ u, f (step x u) := by
  calc
    _ = ∑ y : K × K, if (x.1+y.1)^3 = x.2+y.2 then f y else 0 := by
      simp_rw [← one_step]
      simp [sum_add_distrib,B,applyA]
    _ = ∑ a : K, f (a,x.2+(x.1+a)^3) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      have e (b : K) : ((x.1+a)^3 = x.2+b) ↔ b = x.2+(x.1+a)^3 :=
        ⟨fun h => by rw [h,cancel],fun h => by rw [h,cancel]⟩
      simp [e]
    _ = _ := by
      rw [← Equiv.sum_comp (Equiv.addLeft x.1) (fun a => f (a,x.2+(x.1+a)^3))]
      simp [step,cancel]

theorem degree : regular (graph K) (Fintype.card K-1 : ℝ) := by
  intro x
  have h := B_sum (fun _ : K × K => (1:ℝ)) x
  simp only [B,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  linarith

end TensorFrontier.Expanders.Curve
