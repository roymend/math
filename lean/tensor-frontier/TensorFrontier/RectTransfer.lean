import TensorFrontier.RectPowerSums
import TensorFrontier.SymmetricLower
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Returning to formal polynomials on the rectangular host -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]
variable [CharZero F]
variable {i : Name (n+m)} {U V S T : Finset (Name (n+m))} {p : Moves n m}
  {x y : R F (n+m)} {u v : Value n m F} {f : Term F (n+m)}

theorem rational_ext {G H : Poly F (Fin n) (Fin m)}
    (h : ∀ X : Counting.Table n m, read F X G = read F X H) : G = H := by
  apply MvPolynomial.funext_set (fun _ => Set.range (fun q : ℚ => (q : F)))
    (fun _ => Set.infinite_range_of_injective (Rat.cast_injective (α := F)))
  intro x hx
  choose f e using fun i => hx i (Set.mem_univ _)
  have same : x = fun z => (f z : F) := funext fun z => (e z).symm
  rw [same]
  exact h (fun a b => f (a,b))

theorem read_source {J : Type} [Fintype J] (H : J → Pattern) (z : J → F)
    (X : Counting.Table n m) :
    shadow n m F (source H z (n+m)) X = read F X (∑ j, C (z j) * hom (H j) F n m) := by
  change read F (Square.square X) _ = _
  rw [source,map_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,hom_eval]
  change read F (Square.square X) (C (z j)) * read F (Square.square X)
    (hom (H j) F (n+m) (n+m)) = _
  rw [hom_eval,Square.hom]
  simp [read]

theorem present {P : Poly F (Fin n) (Fin m)}
    (a : (fun X => read F X P) ∈ algebra F n m k ∅) :
    Span .circuit k P := by
  obtain ⟨q,b,e⟩ := a
  obtain ⟨J,i,H,z,rfl,w⟩ := b.presented
  exact ⟨J,i,H,z,rational_ext (fun X => (congrFun e X).symm.trans (read_source H z X)),w⟩

theorem expand {P : Poly F (Fin n) (Fin m)} (h : Span .circuit k P) :
    ∃ q : R F (n+m), Presented .circuit k q ∧ shadow n m F q = fun X => read F X P := by
  obtain ⟨J,i,H,z,rfl,w⟩ := h
  exact ⟨source H z (n+m),⟨J,i,H,z,rfl,w⟩,funext (read_source H z)⟩

end Restriction

end TensorFrontier.Hom.Rectangular
