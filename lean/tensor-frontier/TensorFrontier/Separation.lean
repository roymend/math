import TensorFrontier.CliqueEval
import TensorFrontier.CliqueLower

/-!
# Strict containment of the fixed-parameter Valiant classes

The negative result applies even to degree-component approximation.
There is no uniformity condition on the functions of the parameter.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Clique
variable {F : Type} [Field F] {n k d q : ℕ}
  {S T : Finset (Fin n)} {i j : Fin n}
open Param PolynomiallyBounded
variable {t : ℕ}

theorem no_border_FPT (flats : Flats F) (m : Model) (f p : ℕ → ℕ)
    (hp : PolynomiallyBounded p) :
    ∃ k N, ∀ n ≥ N, ¬m.border (deg k) (f k * p n) (poly F n k) := by
  obtain ⟨b,B,hB⟩ := Hom.absorb hp
  obtain ⟨k,hk⟩ := slopes flats m (b+1)
  obtain ⟨N,hN⟩ := hk.border
  refine ⟨k,B+N+f k,fun n hn small => hN n (by omega) (small.mono ?_)⟩
  rw [pow_succ']
  exact Nat.mul_le_mul (by omega) (hB n (by omega))

theorem not_mem (flats : Flats F) : family F ∉ VFPT F := by
  rintro ⟨f,p,hp,small⟩
  obtain ⟨k,N,hN⟩ := no_border_FPT flats .circuit f p hp
  apply hN N le_rfl
  apply Model.computes.border
  rw [← family_value]
  exact small N k

theorem strict (flats : Flats F) : VFPT F ⊂ VW F 1 :=
  ⟨inclusion F 1,fun sub => not_mem flats (sub (member F))⟩

theorem strict_deg (flats : Flats F) : VFPTdeg F ⊂ VWdeg F 1 :=
  ⟨inclusion_deg F 1,fun sub => not_mem flats (sub (member_deg F)).1⟩

end TensorFrontier.Clique
