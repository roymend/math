import TensorFrontier.RimMatching

/-!
# Rounding alternating four- and six-cycles

On the six-cycle the first and fourth vertices have a common
preferred bit after removing the alternating signs. The cost of
changing the other four bits can be charged to the cycle and the
two preference edges. The central inequalities have 16 and 128
Boolean inputs. Lean decides them in the kernel.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

def phase (x p : Bool) := if p then !x else x

theorem phase_twice (x p : Bool) : phase (phase x p) p = x := by
  cases x <;> cases p <;> rfl

theorem phase_bit (x y p : Bool) : bit (phase x p) (phase y p) = bit x y := by
  cases x <;> cases y <;> cases p <;> rfl

theorem opposite_bit (x y p : Bool) :
    bit (phase x p) (phase y (!p)) = 1 - bit x y := by
  cases x <;> cases y <;> cases p <;> norm_num [bit,phase]

def mis (x y : Bool) : ℕ := if x = y then 0 else 1

theorem mis_eq (x y : Bool) : (mis x y : ℝ) = bit x y := by
  simp [mis,bit]

private theorem four_on_bits :
    ∀ a b c d : Bool, ∃ z : Bool,
      mis a z + mis b z + mis c z + mis d z ≤
        mis a b + mis b c + mis c d + mis d a := by decide +kernel

private theorem six_on_bits :
    ∀ a b c d e f x : Bool, ∃ z : Bool,
      mis b z + mis c z + mis e z + mis f z + 2*mis z x ≤
        mis a b + mis b c + mis c d + mis d e + mis e f + mis f a +
          mis a x + mis d x := by decide +kernel

theorem four_round (a b c d : Bool) :
    ∃ z : Bool, bit a z + bit b z + bit c z + bit d z ≤
        bit a b + bit b c + bit c d + bit d a := by
  obtain ⟨z,h⟩ := four_on_bits a b c d
  refine ⟨z,?_⟩
  simpa only [Nat.cast_add,mis_eq] using Nat.cast_le (α := ℝ) |>.mpr h

theorem six_round (a b c d e f x : Bool) :
    ∃ z : Bool, bit b z + bit c z + bit e z + bit f z + 2*bit z x ≤
        bit a b + bit b c + bit c d + bit d e + bit e f + bit f a +
          bit a x + bit d x := by
  obtain ⟨z,h⟩ := six_on_bits a b c d e f x
  refine ⟨z,?_⟩
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mis_eq] using
    (Nat.cast_le (α := ℝ)).mpr h

end TensorFrontier.Cubic.Parity
