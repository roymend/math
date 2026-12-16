import TensorFrontier.Components
import TensorFrontier.PositiveWidth

/-!
# Single homomorphism polynomials and separate component bounds

The classification for individual graphs has no volume restriction
and requires no monotonicity in the host order. All three models
use the same graph convention and the same polynomial-size predicate.
-/
noncomputable section
open Finset OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom
variable {F : Type} [Field F]

open MvPolynomial PolynomiallyBounded
variable {n : ℕ} {m : Model}

theorem variables_poly :
    PolynomiallyBounded (fun n => Fintype.card (Fin n × Fin n)) := by
  simpa using PolynomiallyBounded.id.mul PolynomiallyBounded.id

namespace Signed
variable (P : Signed F)

/-- The budget is uniform, but approximants can be chosen separately for
each degree, with no consistency required between them. -/
def ComponentsEasy (m : Model) :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n d, d ≤ P.degree n → m.border d (s n) (P.poly n)

theorem components (dp : PolynomiallyBounded P.degree) :
    P.ComponentsEasy m ↔ P.BorderEasy m := by
  constructor
  · rintro ⟨s,sp,h⟩
    exact ⟨_,Model.component_poly variables_poly sp dp,fun n => Model.assemble le_rfl (h n)⟩
  · rintro ⟨s,sp,h⟩
    exact ⟨s,sp,fun n _ hd => (h n).border hd⟩

theorem component_classification [CharZero F] (flats : Flats F) (m : Model)
    (v : P.Total) (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.ComponentsEasy m ↔ P.Bounded m :=
  (P.components dp).trans (classification_of_flats flats m v dp hp).2

end Signed

namespace Pattern
variable (P : Pattern)

theorem only_degree (v) (h : (P.polynomial F n).coeff v ≠ 0) : v.degree = P.deg := by
  rw [P.coefficient] at h
  have pos : 0 < P.multiplicity v := Nat.pos_of_ne_zero (by
    intro e;rw [e,Nat.cast_zero] at h;contradiction)
  obtain ⟨z,rfl⟩ := (tally_pos _ _).mp pos
  exact P.powers_degree z

theorem total_le : (P.polynomial F n).totalDegree ≤ P.deg := by
  rw [totalDegree]
  exact Finset.sup_le fun _ hv => (P.only_degree _ (mem_support_iff.mp hv)).le

end Pattern

namespace Single
variable (F) (P : ℕ → Pattern)

def list : Signed F where
  T _ := Unit
  G n _ := P n
  c _ _ := 1
  reduced _ _ _ _ := Subsingleton.elim _ _
  nonzero _ _ := one_ne_zero

theorem poly (n : ℕ) : (list F P).poly n = (P n).polynomial F n := by
  change (∑ _ : Unit, C (1:F) * (P n).polynomial F n) = _
  simp

theorem count : PolynomiallyBounded (list F P).count := by
  exact const (Fintype.card Unit)

theorem positive [CharZero F] (n : ℕ) : NoCancellation ((list F P).c n) := by
  change NoCancellation (fun _ : Unit => (1:F))
  rintro f ⟨⟨⟩,h⟩
  simpa using (Nat.cast_ne_zero (R := F)).mpr h.ne'

def Exact (m : Model) := ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
  ∀ n, m.computes (s n) ((P n).polynomial F n)

def Border (m : Model) := ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
  ∀ n, m.border (P n).deg (s n) ((P n).polynomial F n)

def Bounded (P : ℕ → Pattern) (m : Model) := ∃ k, ∀ n, (P n).Width m k

theorem iff_bound (m : Model) : (list F P).Bounded m ↔ Bounded P m := by
  simp [Signed.Bounded,list,Bounded]

theorem iff_exact (m : Model) : (list F P).Easy m ↔ Exact F P m := by
  simp only [Signed.Easy,Exact,poly]

variable {F P}

theorem Border.simultaneous (h : Border F P m)
    (dp : PolynomiallyBounded (fun n => (P n).deg)) : (list F P).BorderEasy m := by
  obtain ⟨s,sp,h⟩ := h
  have cost := (const 2).add ((const 3).mul (Model.sim_poly variables_poly (Model.single_poly sp dp)))
  refine ⟨_,cost,fun n => ?_⟩
  rw [poly]
  exact (h n).homogeneous (P n).only_degree _

/-- The pathwidth and treedepth analogues requested on page 14 of
Dwivedi–Pago–Seppelt, together with the treewidth case. -/
theorem classification [CharZero F] (flats : Flats F) (m : Model)
    (dp : PolynomiallyBounded (fun n => (P n).deg)) :
    (Exact F P m ↔ Bounded P m) ∧ (Border F P m ↔ Bounded P m) := by
  have dt : PolynomiallyBounded (list F P).degree :=
    dp.of_le (fun n => by rw [Signed.degree,poly];exact (P n).total_le)
  have w := Signed.positive_classification flats m (positive F P) dt (count F P)
  have eq := (iff_exact F P m).symm.trans (w.1.trans (iff_bound F P m))
  refine ⟨eq,fun h => (iff_bound F P m).mp (w.2.mp (h.simultaneous dp)),?_⟩
  intro h
  obtain ⟨s,sp,b⟩ := eq.mpr h
  exact ⟨s,sp,fun n => (b n).border _⟩

end Single
end TensorFrontier.Hom
