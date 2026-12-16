import TensorFrontier.Grouping
import TensorFrontier.RankBasis
import TensorFrontier.Content
import OAI.LinearAlgebra.MatrixExponent.FieldExtension

/-!
# From a finite restriction to the exponent

This module isolates the transfer so that the imported rectangular
formula is used only once, in RectangleBound.lean.
-/
noncomputable section
namespace TensorFrontier.OddGraph
open Polygon OAI.LinearAlgebra.MatrixExponent OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {s m d N r : ℕ}

private theorem side_pow (N k : ℕ) : side N k = N^k := by
  unfold side
  rw [Real.rpow_natCast,← Nat.cast_pow,Nat.ceil_natCast]

private theorem benchmark_eval (m : ℕ) :
    U ((m:ℝ)+1) 1 1 = (2*(m:ℝ)+3)^2/(4*(m+1)) := by
  have h : (1:ℝ) ≤ min ((m:ℝ)+1) 1 := le_min (by linarith [Nat.cast_nonneg (α := ℝ) m]) le_rfl
  simp only [U,h,↓reduceIte,benchmark]
  rw [max_eq_left (show (0:ℝ) ≤ ((m:ℝ)+1+1)*1-(m+1)*1 by linarith)]
  field_simp
  ring

theorem finite_bound (hN : 2 ≤ N) (hr : 1 ≤ r)
    (hpow : Rectangle.RankLE F (N^(m+1)) N N r)
    (formula : exponent F ((m:ℝ)+1) 1 1 = U (m+1) 1 1) :
    (2*(m:ℝ)+3)^2/(4*(m+1)) ≤ Real.logb N r := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have h0 : (0:ℝ) < r := by exact_mod_cast hr
  rw [← benchmark_eval,← formula]
  have e (n : ℕ) : side n 1 = n := by simp [side]
  apply exponent_le_of_rank (by positivity) (by norm_num) (by norm_num) hN _ _ _ hpow
  · exact (Real.rpow_logb (by linarith) hn.ne' h0).ge
  · rw [← Nat.cast_add_one,side_pow]
  · rw [e]
  · rw [e]

theorem scale_bound (hd : 2 ≤ d) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (h : (2*(m:ℝ)+3)^2/(4*(m+1)) ≤ Real.logb ((d^(s*(m-1)) : ℕ) : ℝ) r) :
    target m ≤ Real.logb d r / s := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hd' : 1 < (d:ℝ) := by exact_mod_cast hd
  have hx := Real.log_pos hd'
  rw [Nat.cast_pow,Real.logb,Real.log_pow,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one] at h
  unfold target
  rw [Real.logb]
  have hm0 := sub_pos.mpr hm'
  field_simp at h ⊢
  linarith only [h]

theorem lower_from_formula (hd : 2 ≤ d) (hm : 2 ≤ m)
    (formula : exponent F ((m:ℝ)+1) 1 1 = U (m+1) 1 1) : target m ≤ tau F m d := by
  classical
  let _ : NeZero d := ⟨by omega⟩
  let _ (i : Vertex m) : Nonempty (Leg Adj d i) := ⟨fun _ => 0⟩
  let _ (i : Vertex m) : Fintype (Leg Adj d i) := by unfold Leg; infer_instance
  apply ArrayTensor.exponent_lower
  intro s r hs hr hpow
  have hn : 2 ≤ d^(s*(m-1)) := Nat.one_lt_pow (by
    exact (Nat.mul_pos hs (by omega : 0 < m-1)).ne') hd
  exact scale_bound hd hm hs (finite_bound hn hr (rectangle hm hd hpow) formula)

end TensorFrontier.OddGraph
