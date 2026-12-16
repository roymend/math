import TensorFrontier.CAT
import Mathlib.Tactic.Ring

/-!
# Recovering geodesic comparison from a squared-distance inequality

A symmetric separating nonnegative function satisfying the comparison
inequality at some interpolant for every weight is already a metric.
The very same interpolants give comparison arcs, including on subintervals.
-/
noncomputable section
open Set
namespace TensorFrontier

structure ComparisonSpace (X : Type*) where
  d : X → X → ℝ
  nn : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x
  sep : ∀ x y, d x y = 0 ↔ x = y
  mix : ∀ a b, ∀ t ∈ Icc (0:ℝ) 1, ∃ m, ∀ z,
    d z m ^ 2 ≤ (1-t)*d z a ^ 2 + t*d z b ^ 2 - t*(1-t)*d a b ^ 2

namespace ComparisonSpace
variable {X : Type*} (S : ComparisonSpace X)

theorem triangle (x y z : X) : S.d x z ≤ S.d x y + S.d y z := by
  rcases (S.nn x y).eq_or_lt with h | h
  · have e := (S.sep x y).mp h.symm
    rw [← h, zero_add, e]
  have k := S.nn y z
  have s := add_pos_of_pos_of_nonneg h k
  have ht : S.d x y / (S.d x y + S.d y z) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg h.le s.le, (div_le_one s).2 (le_add_of_nonneg_right k)⟩
  obtain ⟨m,hm⟩ := S.mix x z _ ht
  have p := (sq_nonneg _).trans (hm y)
  rw [S.symm y x] at p
  rcases k.eq_or_lt with k | k
  · have e := (S.sep y z).mp k.symm
    rw [← k, add_zero, e]
  field_simp at p
  by_contra! hn
  have hneg := mul_pos (mul_pos h k) (sub_pos.mpr (pow_lt_pow_left₀ hn s.le (by decide : (2:ℕ) ≠ 0)))
  linarith only [p, hneg]

@[instance_reducible] def metric : MetricSpace X where
  dist := S.d
  dist_self x := (S.sep x x).mpr rfl
  dist_comm := S.symm
  dist_triangle := S.triangle
  eq_of_dist_eq_zero := (S.sep _ _).mp

private theorem upper {a b : ℝ} (h : a^2 ≤ b^2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra! ha
  nlinarith

private theorem arc_of_pos (a b : X) (h : 0 < S.d a b) :
    letI := S.metric
    Nonempty (Arc a b) := by
  let _ := S.metric
  let l := S.d a b
  have hl : 0 < l := h
  have hm (s : ℝ) : ∃ m, s ∈ Icc 0 l → ∀ z,
      S.d z m ^ 2 ≤ (1-s/l)*S.d z a ^ 2 + (s/l)*S.d z b ^ 2 -
        (s/l)*(1-s/l)*l^2 := by
    by_cases hs : s ∈ Icc 0 l
    · obtain ⟨m,hm⟩ := S.mix a b (s/l) ⟨div_nonneg hs.1 hl.le, (div_le_one hl).mpr hs.2⟩
      exact ⟨m, fun _ => hm⟩
    · exact ⟨a, fun hu => (hs hu).elim⟩
  choose f hf using hm
  have self (x : X) := (S.sep x x).mpr rfl
  have ends (s : ℝ) (hs : s ∈ Icc 0 l) :
      S.d a (f s) = s ∧ S.d b (f s) = l-s := by
    have ha : S.d a (f s) ≤ s := by
      apply upper _ hs.1
      refine (hf s hs a).trans_eq ?_
      rw [self]
      change (1-s/l)*0^2+s/l*l^2-s/l*(1-s/l)*l^2 = _
      field_simp
      ring
    have hb : S.d b (f s) ≤ l-s := by
      apply upper _ (sub_nonneg.mpr hs.2)
      refine (hf s hs b).trans_eq ?_
      rw [self, S.symm b a]
      change (1-s/l)*l^2+s/l*0^2-s/l*(1-s/l)*l^2 = _
      field_simp
      ring
    have q : l ≤ S.d a (f s) + S.d b (f s) := by
      rw [S.symm b]; exact S.triangle _ _ _
    constructor <;> linarith
  have iso (s : ℝ) (hs : s ∈ Icc 0 l) (t : ℝ) (ht : t ∈ Icc 0 l) :
      S.d (f s) (f t) = |s-t| := by
    apply le_antisymm
    · apply upper _ (abs_nonneg _)
      refine (hf t ht (f s)).trans_eq ?_
      rw [S.symm (f s) a, S.symm (f s) b, (ends s hs).1, (ends s hs).2, sq_abs]
      field_simp
      ring
    · apply abs_le.mpr
      have q := S.triangle a (f s) (f t)
      have r := S.triangle a (f t) (f s)
      rw [S.symm (f t) (f s)] at r
      constructor <;> linarith [(ends s hs).1,(ends t ht).1]
  refine ⟨⟨f, ?_, ?_, iso, ?_⟩⟩
  · exact ((S.sep _ _).mp (ends 0 ⟨le_rfl,hl.le⟩).1).symm
  · exact ((S.sep _ _).mp ((ends l ⟨hl.le,le_rfl⟩).2.trans (sub_self l))).symm
  intro z u hu v hv t ht
  change u ∈ Icc 0 l at hu
  change v ∈ Icc 0 l at hv
  let w := (1-t)*u+t*v
  have hw : w ∈ Icc 0 l := by
    have h1 := sub_nonneg.mpr ht.2
    constructor
    · exact add_nonneg (mul_nonneg h1 hu.1) (mul_nonneg ht.1 hv.1)
    · change (1-t)*u+t*v ≤ l
      linarith only [mul_le_mul_of_nonneg_left hu.2 h1, mul_le_mul_of_nonneg_left hv.2 ht.1]
  obtain ⟨m,hcmp⟩ := S.mix (f u) (f v) t ht
  have e := hcmp (f w)
  rw [iso w hw u hu,iso w hw v hv,iso u hu v hv,sq_abs,sq_abs,sq_abs] at e
  have em : f w = m := by
    apply (S.sep _ _).mp
    have r : S.d (f w) m ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      refine e.trans_eq ?_
      unfold w
      ring
    exact sq_eq_zero_iff.mp r
  change S.d z (f w) ^ 2 ≤ _
  rw [em]
  have q := hcmp z
  rw [iso u hu v hv,sq_abs] at q
  exact q

theorem cat0 : letI := S.metric; CAT0 X := by
  let _ := S.metric
  intro a b
  rcases (S.nn a b).eq_or_lt with h|h
  · obtain rfl := (S.sep _ _).mp h.symm
    refine ⟨⟨fun _ => a,rfl,rfl,?_,?_⟩⟩
    · intro u hu v hv
      simp at hu hv
      simp [hu,hv]
    · intro x u hu v hv t ht
      simp at hu hv
      rw [hu,hv]
      exact le_of_eq (by ring)
  · exact S.arc_of_pos a b h

end ComparisonSpace
end TensorFrontier
