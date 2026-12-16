import TensorFrontier.ThreeParts

/-! # Stopping at a product with two light children -/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {F K I H σ : Type} [Field F] [Field K] {t s d : ℕ}
  {o : I → H} {U V S T : Finset H} {p q : MvPolynomial σ K}

namespace Tables

variable [Fintype H] [DecidableEq H] {v : H → ℝ}
  {A : Tables K σ o t}
abbrev PairPolys (σ K : Type) [Field K] := MvPolynomial σ K × MvPolynomial σ K
variable {P : Fin s → PairPolys σ K}

def generators (A : Tables K σ o t) (v : H → ℝ) (P : Fin s → PairPolys σ K)
    (j : Split v) (i : Fin s) : Values K I t :=
  A.part j.left (P i).1 * A.part j.right (P i).2

def Ready (A : Tables K σ o t) (v : H → ℝ) (P : Fin s → PairPolys σ K)
    (p : MvPolynomial σ K) :=
  ∀ S, 1/2 < weight v S → Generated o (A.generators v P) S (A.part S p)

theorem Ready.add (l : A.Ready v P p) (r : A.Ready v P q) : A.Ready v P (p+q) := by
  intro S h
  rw [plus]
  exact (l S h).add (r S h)

theorem Ready.sub (l : A.Ready v P p) (r : A.Ready v P q) : A.Ready v P (p-q) := by
  intro S h
  rw [minus]
  exact (l S h).sub (r S h)

theorem Ready.mul (l : A.Ready v P p) (r : A.Ready v P q) (avail : (p,q) ∈ Set.range P) :
    A.Ready v P (p*q) := by
  intro S h
  rw [times]
  apply Generated.sum
  intro U hU
  have sub := mem_powerset.mp hU
  rcases le_or_gt (weight v U) (1/2) with u|u
  case inr => exact (l _ u).mul sub (A.sees _ _)
  rcases le_or_gt (weight v (S \ U)) (1/2) with a|a
  case inr =>
    rw [mul_comm]
    apply (r _ a).mul sdiff_subset
    apply (A.sees p U).mono
    exact fun i hi => mem_sdiff.mpr ⟨sub hi,fun hx => (mem_sdiff.mp hx).2 hi⟩
  have eq : U ∪ (S \ U) = S := union_sdiff_of_subset sub
  let j : Split v := ⟨(U,S \ U),disjoint_sdiff_self_left.symm,u,a,by
    change 1/2 < weight v (U ∪ (S \ U));rwa [eq]⟩
  obtain ⟨i,hi⟩ := avail
  have w := Generated.one (P := A.generators v P) (o := o) (S := S) j i eq.le
  rw [generators,hi] at w
  exact w

theorem ready_scalar (c : K) : A.Ready v P (C c) := by
  intro S h
  have ne : S ≠ ∅ := by rintro rfl;norm_num [weight] at h
  rw [scalar,ite_eq_right ne]
  exact Generated.zero

theorem ready_input (cap : ∀ i, v i ≤ 1/2) (i : σ) : A.Ready v P (X i) := by
  intro S h
  have ne : S ≠ {A.slot i} := by
    rintro rfl
    simp only [weight,sum_singleton] at h
    exact (cap _).not_gt h
  rw [input,ite_eq_right ne]
  exact Generated.zero

end Tables

end TensorFrontier.Robust
