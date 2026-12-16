import TensorFrontier.Comparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-!
# Normalized Ptolemaic distance tables

The quadratic mass inequality includes multisets. The four-label
instance suffices for all the rounding inequalities used below.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} [Fintype V] [Fintype W] {d : V → V → ℝ} {u v x y z P Q : V}

def Mass (d : V → V → ℝ) : Prop :=
  ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → 2*(∑ i, ∑ j, w i * w j * d i j) ≤ (∑ i, w i)^2

structure Valid (d : V → V → ℝ) : Prop where
  zero : ∀ i, d i i = 0
  sym : ∀ i j, d i j = d j i
  nonneg : ∀ i j, 0 ≤ d i j
  tri : ∀ i j k, d i k ≤ d i j + d j k
  ptolemy : ∀ i j k l, d i k * d j l ≤ d i j * d k l + d i l * d k j
  mass : Mass d

def CAT (d : V → V → ℝ) : Prop :=
  Mass d ∧ ∃ (X : Type) (_ : MetricSpace X) (f : V → X), CAT0 X ∧
    ∀ i j, d i j = dist (f i) (f j)

theorem CAT.valid (cfg : CAT d) : Valid d := by
  obtain ⟨mass,X,mX,f,h,eq⟩ := cfg
  let := mX
  exact ⟨fun i => by simp [eq],fun i j => by rw [eq,eq,dist_comm],
    fun i j => by rw [eq];exact dist_nonneg,fun i j k => by
      simp only [eq];exact dist_triangle _ _ _,fun i j k l => by
      simp only [eq];exact h.ptolemy _ _ _ _,mass⟩

namespace Valid

theorem four (h : Valid d) (a b c e : V) :
    d a b + d a c + d a e + d b c + d b e + d c e ≤ 4 := by
  let w (i : V) : ℝ := (if i = a then 1 else 0) + (if i = b then 1 else 0) +
    (if i = c then 1 else 0) + (if i = e then 1 else 0)
  have sum (f : V → ℝ) : ∑ i, w i * f i = f a + f b + f c + f e := by
    simp [w,add_mul,ite_mul,sum_add_distrib]
  have total : ∑ i, w i = 4 := by simpa using (sum (fun _ => 1)).trans (by norm_num : (1:ℝ)+1+1+1=4)
  have bound := h.mass w (fun i => by unfold w;split_ifs <;> norm_num)
  have row (i : V) : ∑ j, w i * w j * d i j = w i * (d i a + d i b + d i c + d i e) := by
    simp_rw [mul_assoc]
    rw [← mul_sum,sum]
  simp_rw [total,row] at bound
  rw [sum (fun i => d i a + d i b + d i c + d i e)] at bound
  simp only [h.zero] at bound
  linarith only [bound,h.sym a b,h.sym a c,h.sym a e,h.sym b c,h.sym b e,h.sym c e]

theorem unit (h : Valid d) (a b : V) : d a b ≤ 1 := by
  linarith [h.four a a b b,h.zero a,h.zero b]

def defect (d : V → V → ℝ) (a b : V) := 1 - d a b

theorem defect_pos (h : Valid d) (a b : V) : 0 ≤ defect d a b := sub_nonneg.mpr (h.unit a b)

theorem even (h : Valid d) (a b c : V) :
    d a c ≤ 2*(defect d a b + defect d c b) := by
  unfold defect
  linarith only [h.four a b c b,h.zero b,h.sym b c]

end Valid

end TensorFrontier.Cubic
