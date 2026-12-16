import TensorFrontier.CubicLower
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Support rank, border rank and border support rank

Use the same family of normalizations as for ordinary rank. The
coefficient vector can be changed separately at each power, without
assuming it is itself a tensor power. Algebraic limits are taken
over the algebraic closure after the support is fixed.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

variable {V : Type} [Fintype V] {Y : V → Type} {F K : Type*}
  [Field F] [Field K] {s r n : ℕ}

namespace Relax

def Same (T : ArrayTensor F Y) (U : ArrayTensor K Y) := ∀ x, U x ≠ 0 ↔ T x ≠ 0

def extend (T : ArrayTensor F Y) : ArrayTensor (AlgebraicClosure F) Y :=
  algebraMap F (AlgebraicClosure F) ∘ T

def supportRank (T : ArrayTensor F Y) (s r : ℕ) :=
  ∃ U : ArrayTensor F (fun v => Fin s → Y v), Same (T.power s) U ∧ U.RankLE r

def borderRank (T : ArrayTensor F Y) (s r : ℕ) := Border (extend (T.power s)) r

def borderSupportRank (T : ArrayTensor F Y) (s r : ℕ) :=
  ∃ U : ArrayTensor F (fun v => Fin s → Y v), Same (T.power s) U ∧ Border (extend U) r

def relaxed (T : ArrayTensor F Y) (s r : ℕ) :=
  ∃ U : ArrayTensor (AlgebraicClosure F) (fun v => Fin s → Y v),
    Same (T.power s) U ∧ Border U r

def Within (T : ArrayTensor F Y) (R : ℕ → ℕ → Prop) :=
  (∀ s r, (T.power s).RankLE r → R s r) ∧ (∀ s r, R s r → relaxed T s r)

def rate (R : ℕ → ℕ → Prop) :=
  sInf {v : ℝ | ∃ s r : ℕ, 1 ≤ s ∧ 1 ≤ r ∧ R s r ∧ v = Real.logb 2 r / s}

variable {T : ArrayTensor F Y}

theorem extend_rank (h : T.RankLE r) : Border (extend T) r := by
  apply exact_border
  obtain ⟨a,ha⟩ := h
  refine ⟨fun j v x => algebraMap F (AlgebraicClosure F) (a j v x),fun x => ?_⟩
  simp only [extend,Function.comp_apply,ha,map_sum,map_prod]

omit [Fintype V] in
theorem same_extend {U : ArrayTensor F Y} (h : Same T U) : Same T (extend U) := by
  intro x
  simp [extend,h x]

theorem support_within (T : ArrayTensor F Y) : Within T (supportRank T) := by
  refine ⟨fun s r h => ⟨_,fun _ => Iff.rfl,h⟩,?_⟩
  rintro s r ⟨U,same,rank⟩
  exact ⟨_,same_extend same,extend_rank rank⟩

theorem border_within (T : ArrayTensor F Y) : Within T (borderRank T) :=
  ⟨fun _ _ h => extend_rank h,fun _ _ b => ⟨_,same_extend (fun _ => Iff.rfl),b⟩⟩

theorem both_within (T : ArrayTensor F Y) : Within T (borderSupportRank T) := by
  refine ⟨fun _ _ h => ⟨_,fun _ => Iff.rfl,extend_rank h⟩,?_⟩
  rintro s r ⟨U,same,rank⟩
  exact ⟨_,same_extend same,rank⟩

theorem rate_bounds [Nonempty V] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {R : ℕ → ℕ → Prop} (h : Within T R) (v : ℝ)
    (lower : ∀ s r, 1 ≤ s → 1 ≤ r → relaxed T s r → v ≤ Real.logb 2 r/s) :
    v ≤ rate R ∧ rate R ≤ T.exponent 2 := by
  obtain ⟨r,hr,e⟩ := ArrayTensor.finite_rank (T.power 1)
  have low : ∀ x ∈ {x : ℝ | ∃ s r : ℕ, 1 ≤ s ∧ 1 ≤ r ∧ R s r ∧ x = Real.logb 2 r/s},
      v ≤ x := by
    rintro _ ⟨s,r,hs,hr,c,rfl⟩
    exact lower s r hs hr (h.2 s r c)
  refine ⟨le_csInf ⟨_,1,r,le_rfl,hr,h.1 _ _ e,rfl⟩ low,?_⟩
  apply ArrayTensor.exponent_lower
  intro s r hs hr b
  exact csInf_le ⟨v,low⟩ ⟨_,_,hs,hr,h.1 s r b,rfl⟩

end Relax

end TensorFrontier.Cubic
