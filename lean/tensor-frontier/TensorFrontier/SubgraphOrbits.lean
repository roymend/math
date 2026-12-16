import TensorFrontier.InjectivePresentation
import TensorFrontier.MatchingWidth
import TensorFrontier.RigidSymmetry
import TensorFrontier.SubgraphFamily

/-!
# Symmetric gate orbits on square hosts with growing slack

The three models have the same matching criterion. So does
representation by bounded-width homomorphism sums, with no bound
on the number or degrees of their terms. Patterns in this statement
may have parallel edge occurrences.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open MvPolynomial
variable {F : Type} [Field F] [CharZero F]

theorem square_orbits (m : Model) (G : ℕ → Pattern) (c : ℕ → F) (hc : ∀ n, c n ≠ 0)
    (room : ∀ g, ∃ N, ∀ n ≥ N, (G n).l + g ≤ n ∧ (G n).r + g ≤ n) :
    let p := fun n => C (c n) * poly (G n) F n n
    let b := ∃ K, ∀ n, ¬ Matching (G n) K
    (Representable m p ↔ b) ∧ (Sym.Symmetric m p ↔ b) ∧ (Sym.RigidSymmetric m p ↔ b) := by
  intro p b
  have h : Representable m p ↔ b := by
    constructor
    · rintro ⟨w,a⟩
      let k := w+3
      obtain ⟨N,large⟩ := room (k^3 * 2^k)
      refine ⟨k^2 + ∑ i ∈ range N, (G i).l,fun n e => ?_⟩
      by_cases big : N ≤ n
      · have ok := logic_of_presentation (hc n) (a n)
        obtain ⟨l,r⟩ := large n big
        exact counting_lower (by omega : w+1+1 < k)
          (e.mono (Nat.le_add_right ..)) l r 1 one_ne_zero
            (fun X Y same => congrArg ((1:ℚ) * ·) (ok X Y same))
      · have q := single_le_sum (f := fun i => (G i).l) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (lt_of_not_ge big))
        have pos : 0 < k^2 := by unfold k; positivity
        have := e.bounds.1
        omega
    · rintro ⟨K,t⟩
      exact ⟨2*K+1,fun n => presentation (t n) (c n) n m⟩
  exact ⟨h,(Sym.characterization m _).trans h,(Sym.rigid_characterization m _).trans h⟩


end TensorFrontier.Hom.Inj
