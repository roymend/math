import TensorFrontier.MixedWords

/-!
# The mixed difference in one block of the permuted matrix

Comparing with a reference row and a reference column cancels
every contribution except pairs of exceptional slots. This also
covers a diagonal pair of ones, where the factor can have size two.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial
variable {X Y σ F : Type} [Fintype X] [Fintype Y] [Field F]
  {M : X → Y → Bool} {k q : ℕ} (A : Side M k q) (B : Side (Function.swap M) k q)

def contrast := mixed M A.pair.base A.pair.alt B.pair.base B.pair.alt

variable {p : Shuffle X Y}

theorem cell_contrast (pin : Pins A B (permuted M p)) (i j u v) :
    mixed (permuted M p) (A.ref i) (A.pos i u) (B.ref j) (B.pos j v) =
    if marked A B (permuted M p) (A.pos i u) ∧
       marked B A (Function.swap (permuted M p)) (B.pos j v)
    then contrast A B else 0 := by
  let N := permuted M p
  let x := read A B N (A.pos i u)
  let y := read B A (Function.swap N) (B.pos j v)
  have a : read A B N (A.ref i) = A.ref i := by rw [read,ite_eq_left (A.outside_ref i)]
  have b : read B A (Function.swap N) (B.ref j) = B.ref j := by
    rw [read,ite_eq_left (B.outside_ref j)]
  have t (z) : M z (B.ref j) = M z B.pair.base := congrFun (B.ref_type j) z
  have z :
      mixed N (A.ref i) (A.pos i u) (B.ref j) (B.pos j v) =
        mixed M A.pair.base x B.pair.base y := by
    have e : ∀ w t, N w t = M (read A B N w) (read B A (Function.swap N) t) :=
      entries A B pin
    simp only [mixed,e,a,b,A.ref_type,t,x,y]
  have l : ¬ A.Out (A.pos i u) := not_not.mpr (A.inside i u)
  have r : ¬ B.Out (B.pos j v) := not_not.mpr (B.inside j v)
  rw [z]
  change mixed M _ _ _ _ = if marked A B N _ ∧ marked B A (Function.swap N) _ then _ else _
  simp only [x,y,read,ite_eq_right l,ite_eq_right r,contrast,mixed]
  by_cases hu : marked A B N (A.pos i u) <;>
    by_cases hv : marked B A (Function.swap N) (B.pos j v) <;> simp [hu,hv]

variable (N : X → Y → Bool) (T : Table k q σ F)

def difference (i j : Fin k) :=
  ∑ u : Fin q, ∑ v : Fin q,
    (mixed N (A.ref i) (A.pos i u) (B.ref j) (B.pos j v) : MvPolynomial σ F) *
      T (i,u) (j,v)

theorem difference_eq (pin : Pins A B (permuted M p)) (i j) :
    difference A B (permuted M p) T i j =
      (contrast A B : MvPolynomial σ F) * block A B (permuted M p) T i j := by
  simp only [difference,cell_contrast A B pin,block,mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split <;> simp

theorem contrast_ne [CharZero F] (L : Layout M k q) :
    (contrast L.rows L.cols : F) ≠ 0 :=
  Int.cast_ne_zero.mpr L.nz

end TensorFrontier.Hom.Inj.Saturated
