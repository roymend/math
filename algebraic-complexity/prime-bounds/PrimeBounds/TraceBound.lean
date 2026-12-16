import PrimeBounds.Squared
/-! # Lower bound for the scalar trace with one Frobenius input -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

open Twist
namespace Squared
variable {A M : Type} [Fintype A] [Fintype M]


abbrev Letters (M : Type) := Vars (M × M)

/-- The target tr(X^[2] Y Z), with X^[2] denoting entrywise square. -/
def trace (K M : Type) [Field K] [Fintype M] : RF K (Letters M) :=
  ∑ i : M, ∑ j : M, ∑ k : M, (input K ((0,i,j) : Letters M))^2 * input K (1,j,k) * input K (2,k,i)

theorem part_sum {J : Type} [Fintype J] (f : J → RF K I) (n : ℕ) (v) :
    part n (∑ i, f i) v = ∑ i, part n (f i) v := by simp [part]

theorem trace_part (v : Letters M → RF K (Letters M)) :
    part 4 (trace K M) v = form cycle v := by
  rw [trace,trace_eq]
  simp only [part_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp [pow_two,part4,part3,part2,part1]

theorem parameter (i : I) : (input K i)^2 - input K i ≠ 0 := by
  have hn : input K i ≠ 0 := (map_ne_zero_iff _ embed_inj).mpr (MvPolynomial.X_ne_zero i)
  intro h
  have e : input K i = 1 := mul_left_cancel₀ hn (by simpa [pow_two] using sub_eq_zero.mp h)
  have hi : (MvPolynomial.X i : MvPolynomial I K) = 1 := embed_inj (e.trans (map_one _).symm)
  have := congrArg MvPolynomial.constantCoeff hi
  simp at this

theorem from_log {s : ℕ} {B : Type} [Fintype B] [Nonempty B] [Nonempty M]
    (hb : Fintype.card B ≤ 3*(s+1))
    (h : exponent * fee M ≤ fee (B × Bool) + 28) :
    (Fintype.card M : ℝ)^exponent ≤ 1610612736 * (s+1 : ℝ) := by
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h
  have hm : (0:ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hp : (0:ℝ) < Fintype.card (B × Bool) := by exact_mod_cast Fintype.card_pos
  rw [mul_comm exponent,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_add (by norm_num : (0:ℝ) < 2),
    fee,fee,Real.rpow_logb (by norm_num) (by norm_num) hm,
    Real.rpow_logb (by norm_num) (by norm_num) hp] at hh
  have hb' : (Fintype.card B : ℝ) ≤ 3*(s+1:ℝ) := by exact_mod_cast hb
  norm_num [Fintype.card_prod] at hh
  linarith

theorem trace_bound [CharP K 2] [Nonempty M] (fl : Flats (RF K (Letters M)))
    {s : ℕ} {T : Set (RF K (Letters M))}
    (h : Run (constants K (Letters M)) (initial (constants K (Letters M))) s T)
    (he : trace K M ∈ T) :
    (Fintype.card M : ℝ)^exponent ≤ 1610612736 * (s+1 : ℝ) := by
  obtain ⟨B,b,hb,Q,hn,hQ⟩ := normal_form h he
  have : CharP (RF K (Letters M)) 2 :=
    ((val K (Letters M)).charP_iff (RingHom.injective _) 2).mp inferInstance
  apply from_log hn
  exact quartic_bound fl Q (fun v => (trace_part v).symm.trans (hQ v))
    (parameter (Classical.arbitrary (Letters M)))

end Squared
end Circuit
end PrimeBounds
