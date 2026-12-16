import TensorFrontier.ParityAtoms

/-!
# The two parity instances give different weighted answers

The signs from interpolation have already been removed. The remaining
multiplicities are natural numbers, so a single compatible assignment
suffices on the zero-charge instance.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Parity

open MvPolynomial
variable {k : ℕ} {G : Pattern}

def test (c : Row k) : Table k (alphabet k) Unit ℚ :=
  fun x y => if compatible c x y then 1 else 0

def accepts (c : Row k) (a b : Fin k → Letter k) :=
  ∀ p : Pair k, compatible c (p.1,a p.1) (p.2,b p.2)

def total (G : Pattern) (c : Row k) : ℕ :=
  ∑ a : Fin k → Letter k, ∑ b : Fin k → Letter k,
    if accepts c a b then mass G a b else 0

theorem measured (G : Pattern) (c : Row k) :
    filtered G (test c) = C (total G c : ℚ) := by
  rw [positive_sum]
  simp only [total,Nat.cast_sum,map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : accepts c a b
  · have e : target (test c) a b = 1 :=
      prod_eq_one fun p _ => ite_eq_left (h p)
    simp [h,e]
  · obtain ⟨p,hp⟩ := not_forall.mp h
    have e : target (test c) a b = 0 := prod_eq_zero (mem_univ p) (ite_eq_right hp)
    simp [h,e]

theorem separates (m : Matching G (Sq k)) (o : Fin k) :
    filtered G (test (0 : Row k)) ≠ filtered G (test (unitBit o 1)) := by
  let z : Fin k → Letter k := fun _ => unpack.symm 0
  have h : accepts 0 z z := fun _ => zero_test _ _
  have pos : 0 < total G (0 : Row k) := by
    unfold total
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,mem_univ _,?_⟩
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨z,mem_univ _,?_⟩
    rw [ite_eq_left h]
    exact mass_pos m z z
  have zero : total G (unitBit o 1) = 0 := by
    exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right (impossible o a b)
  rw [measured,measured,zero,Nat.cast_zero,map_zero]
  exact C_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne')

end TensorFrontier.Hom.Inj.Parity
