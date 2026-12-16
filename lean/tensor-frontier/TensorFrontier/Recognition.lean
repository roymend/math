import TensorFrontier.Outlook

/-!
# All five complexity tests in one statement

The alternatives in the hypothesis apply to the whole family.
The coefficient condition puts no bound on the order of a pattern.
-/
noncomputable section
open Finset OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom

variable {F : Type} [Field F]

/-- Positive images under one additive functional suffice to prevent
cancellation. For example, take the identity for positive real weights.
The condition can also hold when the coefficients are nonreal. -/
theorem NoCancellation.of_functional {T : Type} [Fintype T] {c : T → F}
    (L : F →+ ℝ) (pos : ∀ i, 0 < L (c i)) : NoCancellation c := by
  rintro f ⟨i,hi⟩ e
  have h : 0 < ∑ j, (f j : ℝ) * L (c j) := by
    refine sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pos j).le) ?_
    exact ⟨i,mem_univ _,mul_pos (Nat.cast_pos.mpr hi) (pos _)⟩
  have z := congrArg L e
  have a (j : T) : L (c j * (f j : F)) = (f j : ℝ) * L (c j) := by
    rw [mul_comm,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  rw [map_sum,map_zero] at z
  exact h.ne' (by simpa only [a] using z)

variable [CharZero F]

namespace Signed
variable (P : Signed F)

/-- Empty lists are permitted. In the first alternative the vertex
bound is per pattern. In the second it is per side. -/
def Conditions : Prop :=
  P.Total ∨
    (∃ δ : ℝ, 0 < δ ∧ ∀ n i, (↑(max (P.G n i).l (P.G n i).r) : ℝ) ≤ (1-δ)*n) ∨
    (∀ n, NoCancellation (P.c n))

def Tests (m : Model) : Prop :=
  (P.Easy m ↔ P.Bounded m) ∧
  (P.BorderEasy m ↔ P.Bounded m) ∧
  (P.ComponentsEasy m ↔ P.Bounded m) ∧
  (Sym.Symmetric m P.poly ↔ P.Bounded m) ∧
  (Sym.RigidSymmetric m P.poly ↔ P.Bounded m)

variable {P}

theorem recognition (flats : Flats F) (m : Model) (ok : P.Conditions)
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) : P.Tests m := by
  suffices P.Classification m ∧ (Sym.RigidSymmetric m P.poly ↔ P.Bounded m) by
    obtain ⟨⟨exactTest,borderTest⟩,rigidTest⟩ := this
    exact ⟨exactTest,borderTest,(P.components dp).trans borderTest,
      (Sym.rigid_iff m _).symm.trans rigidTest,rigidTest⟩
  rcases ok with total|⟨δ,pos,slack⟩|nc
  · exact ⟨classification_of_flats flats m total dp hp,rigid m total (wide_of_poly hp)⟩
  · obtain ⟨a,ha,h⟩ := margin_of_real pos slack
    exact ⟨classification_slack flats.input (exclusion m) pos slack dp hp,rigid_slack m ha h⟩
  · exact ⟨positive_classification flats m nc dp hp,rigid_positive m nc⟩

end Signed

end TensorFrontier.Hom
