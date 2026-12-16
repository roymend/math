import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Deleting rows and columns in a Boolean matrix

Every mixed difference vanishes on a rectangle precisely when the
remaining matrix depends on at most one coordinate. Empty rectangles
and constant matrices are included.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

variable {X Y : Type}

def RowOnly (M : X → Y → Bool) (U : Finset X) (V : Finset Y) :=
  ∀ x ∉ U, ∀ y ∉ V, ∀ z ∉ V, M x y = M x z

def Thin (M : X → Y → Bool) (t : ℕ) :=
  ∃ (U : Finset X) (V : Finset Y), U.card + V.card ≤ t ∧
    (RowOnly M U V ∨ RowOnly (Function.swap M) V U)

def bit (b : Bool) : ℤ := b.toNat

def mixed (M : X → Y → Bool) (a b : X) (c d : Y) :=
  bit (M b d) - bit (M b c) - (bit (M a d) - bit (M a c))

theorem mixed_swap (M : X → Y → Bool) (a b : X) (c d : Y) :
    mixed (Function.swap M) c d a b = mixed M a b c d := by
  simp only [mixed, Function.swap]
  ring

private theorem equal_bits (u v w z : Bool)
    (a : bit u - bit v = bit w - bit z) (b : u ≠ v) : u = w ∧ v = z := by
  revert a b
  revert u v w z
  decide

theorem thin_iff (M : X → Y → Bool) (t : ℕ) :
    Thin M t ↔ ∃ (U : Finset X) (V : Finset Y), U.card + V.card ≤ t ∧
      ∀ a ∉ U, ∀ b ∉ U, ∀ c ∉ V, ∀ d ∉ V, mixed M a b c d = 0 := by
  constructor
  · rintro ⟨U,V,p,h⟩
    refine ⟨U,V,p,fun a ha b hb c hc d hd => ?_⟩
    rcases h with h|h
    · rw [mixed,h a ha d hd c hc,h b hb d hd c hc]
      ring
    · rw [← mixed_swap,mixed,h c hc b hb a ha,h d hd b hb a ha]
      ring
  · rintro ⟨U,V,p,h⟩
    refine ⟨U,V,p,or_iff_not_imp_left.mpr ?_⟩
    intro no
    unfold RowOnly at no
    push Not at no
    obtain ⟨a,ha,c,hc,d,hd,ne⟩ := no
    have col (x) (hx : x ∉ U) : M a c = M x c := by
      have eq := h a ha x hx c hc d hd
      unfold mixed at eq
      exact (equal_bits _ _ _ _ (sub_eq_zero.mp eq).symm (Ne.symm ne)).2
    intro y hy x hx z hz
    have eq := h x hx z hz c hc y hy
    unfold mixed at eq
    have t : bit (M z y) = bit (M x y) := by rw [← col z hz,← col x hx] at eq; omega
    change M x y = M z y
    revert t
    cases M x y <;> cases M z y <;> decide

theorem Thin.larger {M : X → Y → Bool} {u v : ℕ} (h : Thin M u) (le : u ≤ v) :
    Thin M v := by
  obtain ⟨U,V,p,a⟩ := h
  exact ⟨U,V,p.trans le,a⟩

end TensorFrontier.Hom.Inj.Saturated
