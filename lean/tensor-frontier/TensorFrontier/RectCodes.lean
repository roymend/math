import TensorFrontier.RectShadow
import TensorFrontier.GateNames
import TensorFrontier.Addresses

/-!
# Small supports from gate addresses

The square dynamic program supplies an address containing an ordered
list of names. A change of an address is witnessed by just one name.
Consequently the polynomial orbit bound controls a support even when
the list of address slots has no fixed length bound.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]

variable {I : Type}

def codes (N : ℕ) (I : Type) : Sym.Action N (I → Option (Name N)) where
  move π x a := (x a).map (ix π)
  one x := by funext a;cases x a <;> simp
  mul π ρ x := by
    funext a
    dsimp only
    cases x a <;> rfl

theorem distinguish (x : I → Option (Name n)) : (codes n I).Distinguishable 1 x := by
  intro π h
  obtain ⟨a,t⟩ := Function.ne_iff.mp h
  change (x a).map (ix π) ≠ x a at t
  cases eq : x a with
  | none => exact (t (by simp [eq])).elim
  | some i =>
    refine ⟨{i},by simp,fun σ τ u v e => t ?_⟩
    have b : (x a).map (ix σ) = (x a).map (ix (π*τ)) := congrFun e a
    simpa only [eq,Option.map_some,Sym.ix_mul,u i (mem_singleton_self _),
      v i (mem_singleton_self _)] using b.symm

def Labeled {N : ℕ} (D : Sym.DAG F N) (k : ℕ) :=
  ∀ g, ∃ S : Finset (Name N), S.card ≤ k ∧ ∀ π ρ : Γ N,
    (∀ j ∈ S, ix π j = ix ρ j) → D.lift π g = D.lift ρ g

theorem labeled (d : ℕ) :
    ∃ k, ∀ N, ∀ D : Sym.DAG F N, Sym.Address N D.lift →
      D.SmallOrbits ((N+1)^d) → Labeled D k := by
  obtain ⟨H,w⟩ := Sym.Action.support_bound (2*d) 1
  refine ⟨2*(H+2)+2*(2*d),fun N D A h g => ?_⟩
  by_cases small : N < H+2
  · refine ⟨univ,by simp [Sym.Name];omega,fun π ρ a => ?_⟩
    have z : π = ρ := funext fun b => Equiv.ext fun j =>
      congrArg Prod.snd (a (b,j) (mem_univ _))
    rw [z]
  have p : D.SmallOrbits (N^(2*d)) := by
    intro u
    have a : 2*N ≤ N*N := Nat.mul_le_mul_right _ (by omega)
    rw [pow_mul,pow_two]
    exact (h u).trans (Nat.pow_le_pow_left (by omega) _)
  let B := codes N A.I
  have renamed (π) : B.move π (A.code g) = A.code (D.lift π g) :=
    funext fun i => (A.rename π g i).symm
  have b := w N (by omega) B (A.code g) (distinguish _)
    (Sym.DAG.orbit_bound (g := g) p (fun π ρ e => by rw [renamed,renamed,e]))
  refine ⟨B.names (A.code g),by omega,fun π ρ a =>
    A.faithful _ _ ((A.stable π g).trans (A.stable ρ g).symm) ?_⟩
  have fix : Fixes (B.names (A.code g)) (ρ⁻¹*π) := fun i hi => by
    rw [Sym.ix_mul,a i hi,Sym.ix_inv]
  have t := (B.least_names (A.code g)).supports _ fix
  rw [B.mul] at t
  have e := congrArg (B.move ρ) t
  rw [B.redo,renamed,renamed] at e
  exact congrFun e

end Restriction

end TensorFrontier.Hom.Rectangular
