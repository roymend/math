import TensorFrontier.TypeGap
import Mathlib.Data.Finset.Max

/-!
# Isolating a pair of row types

At fixed opposite endpoints, minimize Hamming distance subject to
a nonzero mixed difference. A third admissible vector between the
endpoints would permit a strictly shorter choice. Thus it suffices
to test coordinates on which the two chosen rows agree.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

variable {X Y : Type} (M : X → Y → Bool)

def Between (a b x : X) := ∀ y, M a y = M b y → M x y = M a y

structure Pairing [Fintype X] (h L : ℕ) where
  base : X
  alt : X
  gap : Margin M h L
  first : h ≤ mass M base
  second : h ≤ mass M alt
  distinct : M base ≠ M alt
  isolate : ∀ x, h ≤ mass M x → Between M base alt x →
    M x = M base ∨ M x = M alt

section
variable [Fintype Y]

def diffs (a b : X) := univ.filter fun y => M a y ≠ M b y

theorem closer {a b x : X} (t : Between M a b x) (u : M x ≠ M b) :
    (diffs M a x).card < (diffs M a b).card := by
  apply card_lt_card
  constructor
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ y,fun h => (mem_filter.mp hy).2 (t y h).symm⟩
  intro sub
  apply u
  ext y
  by_cases e : M a y = M b y
  · exact (t y e).trans e
  have ne := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ y,e⟩))).2
  generalize M x y = p at *
  generalize M a y = q at *
  generalize M b y = r at *
  cases p <;> cases q <;> cases r <;> simp_all

omit [Fintype Y] in
theorem reversed {a b x : X} (t : Between M a b x) : Between M b a x :=
  fun y e => (t y e.symm).trans e.symm

theorem diffs_swap (a b : X) : diffs M a b = diffs M b a := by
  ext y
  simp [diffs,ne_comm]

end
variable [Fintype X] [Fintype Y] {a b : X} {c d : Y} {h L : ℕ}

theorem isolate_pair (g : Margin M h L) (ha : h ≤ mass M a) (hb : h ≤ mass M b)
    (mix : mixed M a b c d ≠ 0) :
    ∃ P : Pairing M h L, mixed M P.base P.alt c d ≠ 0 := by
  let ok := fun p : X × X => h ≤ mass M p.1 ∧ h ≤ mass M p.2 ∧
    mixed M p.1 p.2 c d ≠ 0
  obtain ⟨⟨u,v⟩,huv,minimal⟩ := exists_min_image (univ.filter ok)
    (fun p => (diffs M p.1 p.2).card) ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ha,hb,mix⟩⟩
  obtain ⟨hu,hv,m⟩ := (mem_filter.mp huv).2
  have n : M u ≠ M v := fun e => m (by simp [mixed,e])
  refine ⟨⟨u,v,g,hu,hv,n,?_⟩,m⟩
  intro x hx t
  by_contra! ne
  have first : mixed M u x c d = 0 := by
    by_contra nz
    exact (closer M t ne.2).not_ge (minimal (u,x)
      (mem_filter.mpr ⟨mem_univ _,hu,hx,nz⟩))
  have second : mixed M v x c d = 0 := by
    by_contra nz
    have w := closer M (reversed M t) ne.1
    rw [diffs_swap M v u] at w
    exact w.not_ge (minimal (v,x) (mem_filter.mpr ⟨mem_univ _,hv,hx,nz⟩))
  apply m
  change mixed M u v c d = 0
  unfold mixed at *
  omega

end TensorFrontier.Hom.Inj.Saturated
