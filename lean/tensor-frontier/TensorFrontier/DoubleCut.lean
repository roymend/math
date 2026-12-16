import TensorFrontier.Subcubic

/-! # Exact cut formula for the completion by two layers -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Subcubic

variable {V : Type} (G : Subcubic V)

def layer (c : V × Bool → Bool) (b : Bool) (v : V) := c (v,b)

def bonus (c : V × Bool → Bool) (v : V) (i : Fin 3) :=
  (1 - (G.used v i : ℝ)) * bit (c (v,true)) (c (v,false))

theorem port_value (c : V × Bool → Bool) (v : V) (i : Fin 3) :
    cut c (v,true) (G.double.dst (v,true) i) +
      cut c (v,false) (G.double.dst (v,false) i) =
    cut (layer c true) v (G.dst v i) + cut (layer c false) v (G.dst v i) +
      2 * G.bonus c v i := by
  by_cases h : (G.mate (v,i)).1 = v
  · simp [cut,layer,Network.dst,double,put,dst,bonus,used,bit,h,
      eq_comm (a := c (v,false)) (b := c (v,true))]
    split <;> norm_num
  · simp [cut,layer,Network.dst,double,put,dst,bonus,used,h]

variable [Fintype V]

theorem cut_formula (c : V × Bool → Bool) :
    G.double.value c = G.value (layer c true) + G.value (layer c false) +
      ∑ v, ∑ i, G.bonus c v i := by
  have h := Finset.sum_congr (s₁ := univ) rfl (fun v _ =>
    Finset.sum_congr (s₁ := univ) rfl (fun i _ => G.port_value c v i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  unfold Network.value Network.score value
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
  linarith only [h]

theorem missing :
    ∑ v, ∑ i, (1 - (G.used v i : ℝ)) = 3 * Fintype.card V - G.total := by
  simp [sum_sub_distrib,total,mul_comm]

theorem upper (c : V × Bool → Bool) :
    G.double.value c ≤ 2 * G.maxCut + (3 * Fintype.card V - G.total) := by
  have h (v : V) (i : Fin 3) : G.bonus c v i ≤ 1 - (G.used v i : ℝ) := by
    unfold bonus used bit
    split <;> split <;> norm_num
  rw [cut_formula,← G.missing,two_mul]
  exact add_le_add (add_le_add (G.le_cut _) (G.le_cut _))
    (sum_le_sum fun v _ => sum_le_sum fun i _ => h v i)

def opposite (c : V → Bool) (z : V × Bool) := if z.2 then c z.1 else !(c z.1)

theorem lower (c : V → Bool) :
    G.double.value (opposite c) = 2 * G.value c + (3 * Fintype.card V - G.total) := by
  have bonus_eq (v : V) (i : Fin 3) :
      G.bonus (opposite c) v i = 1 - (G.used v i : ℝ) := by
    simp [bonus,opposite,bit]
  have h : G.value (layer (opposite c) false) = G.value c := by
    simp [value,layer,opposite,cut,bit]
  rw [cut_formula,h,two_mul,← G.missing]
  simp_rw [bonus_eq]
  rfl

/-- Two copies of a subcubic graph with n vertices and m edges have
exact optimum 2M + 3n - 2m after matching the unused ports. -/
theorem regularization :
    G.double.maxCut = 2 * G.maxCut + (3 * Fintype.card V - G.total) := by
  apply le_antisymm (G.upper G.double.best)
  rw [maxCut,← G.lower G.best]
  exact G.double.cut_le _

end TensorFrontier.Cubic.Subcubic
