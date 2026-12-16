import TensorFrontier.TerminalCost

/-!
# Ordinary cut tables are feasible on a real line
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} [Fintype V] [Fintype W] {d : V → V → ℝ} {u v x y z P Q : V}

def bit (a b : Bool) : ℝ := if a = b then 0 else 1
def cut (c : V → Bool) (x y : V) := bit (c x) (c y)
def flag (b : Bool) : ℝ := if b then 1 else 0

theorem cut_mass (c : V → Bool) : Mass (cut c) := by
  intro w _
  let z (i : V) := w i * flag (c i)
  have split (i j : V) : w i * w j * cut c i j =
      z i * w j + w i * z j - 2 * z i * z j := by
    unfold z cut
    cases c i <;> cases c j <;> simp [flag,bit]
    ring
  simp_rw [split]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  nlinarith [sq_nonneg ((∑ i, w i) - 2*(∑ i, z i))]

theorem real_cat : CAT0 ℝ := by
  intro a b
  rcases le_total a b with le|le
  · refine ⟨fun t => a+t,by simp,?_,?_,?_⟩
    · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr le)];ring
    · intro u _ v _
      simp only [Real.dist_eq,add_sub_add_left_eq_sub]
    intro x u _ v _ t _
    simp only [Real.dist_eq,sq_abs]
    exact le_of_eq (by ring)
  · refine ⟨fun t => a-t,by simp,?_,?_,?_⟩
    · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)];ring
    · intro u _ v _
      rw [Real.dist_eq,show a-u-(a-v)=-(u-v) by ring, abs_neg]
    intro x u _ v _ t _
    simp only [Real.dist_eq,sq_abs]
    exact le_of_eq (by ring)

theorem cut_cat (c : V → Bool) : CAT (cut c) := by
  refine ⟨cut_mass c,ℝ,inferInstance,fun x => flag (c x),real_cat,?_⟩
  intro i j
  change bit (c i) (c j) = dist (flag (c i)) (flag (c j))
  cases c i <;> cases c j <;> norm_num [bit,flag,Real.dist_eq]

theorem bridge (h : Valid d) (P Q u v : V) (i j : Bool) :
    d u v ≤ d u (target P Q i) + bit i j + d v (target P Q j) := by
  let a := target P Q i
  let b := target P Q j
  have ab : d a b ≤ bit i j := by
    by_cases same : i = j
    · subst j;simp [a,b,h.zero,bit]
    simpa [bit,same] using h.unit a b
  linarith only [h.tri u a v,h.tri a b v,h.sym b v, ab]

end TensorFrontier.Cubic
