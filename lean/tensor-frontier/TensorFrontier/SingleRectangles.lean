import TensorFrontier.SingleLower
import TensorFrontier.SingleUpper

/-!
# A single pattern separates symmetric circuits from counting on simple graphs

Dawar, Pago and Seppelt, arXiv:2502.06740v4, Theorems 5.2(1) and 6.1.
Work on arbitrary schedules of rectangular dimensions. The one pattern
at each index is a biclique, even when the aspect ratio is unbounded.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular.OnePattern

open TensorFrontier.Hom.Inj
open TensorFrontier.Hom.Inj.Parity (Row Matrix Letter Palette compatible Correct parity_game
  slide move_twice alphabet unpack zero_test translated impossible unitBit)
variable {k d n m : ℕ}

theorem less (h : k*2^k ≤ min n m) : k ≤ min n m := by
  have v : 0 < 2^k := by positivity
  exact le_trans (by simpa using Nat.mul_le_mul_left k v) h

def options (n m : ℕ) := (range (min n m+1)).filter fun k =>
  k*2^k ≤ min n m ∧ (min n m)^k ≤ n+m+1

theorem member : k ∈ options n m ↔ k*2^k ≤ min n m ∧ (min n m)^k ≤ n+m+1 := by
  simp only [options,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (less h.1),h⟩⟩

theorem nonempty (n m : ℕ) : (options n m).Nonempty :=
  ⟨0,member.mpr (by simp)⟩

def size (n m : ℕ) := (options n m).max' (nonempty n m)

theorem fits (n m : ℕ) :
    size n m * 2^(size n m) ≤ min n m ∧ (min n m)^(size n m) ≤ n+m+1 :=
  member.mp (max'_mem _ _)

variable {I F : Type} [Field F] (n m : I → ℕ)

def exampleFamily (F : Type) [Field F] (i : I) :=
  polynomial (size (n i) (m i)) (n i) (m i) F

theorem cheap (F : Type) [Field F] : SmallRigid (exampleFamily n m F) :=
  ⟨_,price,fun i => upper F (less (fits (n i) (m i)).1) (fits _ _).2⟩

variable {n m} [CharZero F]

def SimpleBounded (P : Family (F := F) n m) :=
  ∃ d, ∀ i X Y, Binary X → Binary Y → Counting.Indist d X Y → read F X (P i) = read F Y (P i)

theorem simple {P : Family (F := F) n m} (h : Bounded P) : SimpleBounded P := by
  obtain ⟨d,w⟩ := h
  exact ⟨d,fun i X Y _ _ => w i X Y⟩

theorem necessary (h : SimpleBounded (exampleFamily n m F)) : Comparable n m := by
  obtain ⟨d,t⟩ := h
  have le (i) : size (n i) (m i) ≤ d+1 := by
    by_contra! b
    obtain ⟨l,r⟩ := le_min_iff.mp (fits (n i) (m i)).1
    apply lower b l r
    intro X Y p q u
    have w := t i X Y p q u
    have same (T : Counting.Table (n i) (m i)) : read F T (exampleFamily n m F i) =
        (((complete (size (n i) (m i))).hom T : ℚ) : F) := by
      simp [read,exampleFamily,polynomial,Pattern.hom]
    rw [same,same] at w
    exact Rat.cast_injective (α := F) w
  refine ⟨d+2,(d+2)*2^(d+2),fun i a => ?_⟩
  by_contra! b
  have j : d+2 ≤ size (n i) (m i) := le_max' _ (d+2) (member.mpr ⟨a,by omega⟩)
  exact (Nat.not_succ_le_self _) (j.trans (le i))

theorem criterion (n m : I → ℕ) (F : Type) [Field F] [CharZero F] :
    ((∀ P : Family (F := F) n m, SmallOrbits P → SimpleBounded P) ↔ Comparable n m) ∧
    ((∀ P : Family (F := F) n m, SmallRigid P → SimpleBounded P) ↔ Comparable n m) := by
  have e := cheap n m F
  exact ⟨⟨fun h => necessary (h _ e.orbits),fun a _ t => simple (t.width a)⟩,
    fun h => necessary (h _ e),fun a _ t => simple (t.orbits.width a)⟩

end TensorFrontier.Hom.Rectangular.OnePattern
