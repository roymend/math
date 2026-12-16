import TensorFrontier.RankBasis
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive

/-!
# The limit defining asymptotic rank

For a nonzero finite array the infimum in Rank.lean agrees with the
base-b logarithm of the ordinary limit of roots of CP ranks. We prove
the product estimate on the grouped arrays and apply Fekete's lemma.
-/
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace TensorFrontier.ArrayTensor

variable {F : Type*} [Field F] {V : Type} [Fintype V] {X : V → Type}

theorem power_add_rank {s t a b : ℕ} (T : ArrayTensor F X)
    (h : (T.power s).RankLE a) (k : (T.power t).RankLE b) :
    (T.power (s+t)).RankLE (a*b) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  let e : Fin a × Fin b ≃ Fin (a*b) := finProdFinEquiv
  refine ⟨fun j i x => A (e.symm j).1 i (x ∘ Fin.castAdd t) *
    B (e.symm j).2 i (x ∘ Fin.natAdd s), fun x => ?_⟩
  have split : T.power (s+t) x =
      T.power s (fun i => x i ∘ Fin.castAdd t) *
      T.power t (fun i => x i ∘ Fin.natAdd s) := Fin.prod_univ_add _
  rw [split,hA,hB,sum_mul_sum]
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply,prod_mul_distrib]

variable [Nonempty V] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

private theorem has_rank (T : ArrayTensor F X) : ∃ r, T.RankLE r := by
  obtain ⟨r,_,h⟩ := finite_rank T
  exact ⟨_,h⟩

def cpRank (T : ArrayTensor F X) : ℕ := Nat.find (has_rank T)

theorem cpRank_spec (T : ArrayTensor F X) : T.RankLE T.cpRank :=
  Nat.find_spec (has_rank T)

theorem cpRank_min {T : ArrayTensor F X} {r : ℕ} (h : T.RankLE r) :
    T.cpRank ≤ r := Nat.find_min' (has_rank T) h

theorem cpRank_pow_pos (T : ArrayTensor F X) (nz : ∃ x, T x ≠ 0) (s : ℕ) :
    1 ≤ (T.power s).cpRank := by
  obtain ⟨x,hx⟩ := nz
  have pos : T.power s (fun i _ => x i) ≠ 0 := by
    simpa [power] using pow_ne_zero s hx
  by_contra! bad
  have h := (T.power s).cpRank_spec
  rw [show (T.power s).cpRank = 0 by omega] at h
  obtain ⟨a,ha⟩ := h
  exact pos (by rw [ha]; simp)

variable (T : ArrayTensor F X) (nz : ∃ x, T x ≠ 0) {b : ℕ} (hb : 2 ≤ b)
include nz hb

theorem power_subadditive :
    Subadditive (fun s => Real.logb b (T.power s).cpRank) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have pos (s : ℕ) : (0:ℝ) < (T.power s).cpRank := by
    exact_mod_cast cpRank_pow_pos T nz s
  intro s t
  rw [← Real.logb_mul (pos s).ne' (pos t).ne',← Nat.cast_mul]
  apply Real.logb_le_logb_of_le hb' (pos _)
  exact_mod_cast cpRank_min (power_add_rank T (T.power s).cpRank_spec (T.power t).cpRank_spec)

theorem tendsto_log_rank :
    Tendsto (fun s : ℕ => Real.logb b (T.power s).cpRank / s) atTop (𝓝 (T.exponent b)) := by
  have h := power_subadditive T nz hb
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have bounded : BddBelow (Set.range (fun s : ℕ => Real.logb b (T.power s).cpRank / s)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,rfl⟩
    exact div_nonneg (Real.logb_nonneg hb' (by exact_mod_cast cpRank_pow_pos T nz s))
      (Nat.cast_nonneg _)
  have value : T.exponent b = h.lim := by
    apply le_antisymm
    · rw [Subadditive.lim]
      apply le_csInf (by simp)
      rintro _ ⟨s,hs,rfl⟩
      apply csInf_le
      · refine ⟨0,?_⟩
        rintro _ ⟨t,r,_,hr,_,rfl⟩
        exact div_nonneg (Real.logb_nonneg hb' (by exact_mod_cast hr)) (Nat.cast_nonneg _)
      exact ⟨s,_,hs,T.cpRank_pow_pos nz s,(T.power s).cpRank_spec,rfl⟩
    · apply exponent_lower
      intro s r hs _ hr
      refine (h.lim_le_div bounded (show s ≠ 0 by omega)).trans ?_
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Real.logb_le_logb_of_le hb' (by exact_mod_cast cpRank_pow_pos T nz s)
        (by exact_mod_cast cpRank_min hr)
  rw [value]
  exact h.tendsto_lim bounded

theorem tendsto_rank_root :
    Tendsto (fun s : ℕ => ((T.power s).cpRank : ℝ) ^ (1/(s:ℝ))) atTop
      (𝓝 ((b:ℝ) ^ T.exponent b)) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have h := (Real.continuous_const_rpow hb0.ne').continuousAt.tendsto.comp
    (T.tendsto_log_rank nz hb)
  refine h.congr fun s => ?_
  have hpos : (0:ℝ) < (T.power s).cpRank := by exact_mod_cast cpRank_pow_pos T nz s
  simp only [Function.comp_apply,div_eq_mul_inv,Real.rpow_mul hb0.le,
    Real.rpow_logb hb0 hb'.ne' hpos,one_mul]

end TensorFrontier.ArrayTensor
