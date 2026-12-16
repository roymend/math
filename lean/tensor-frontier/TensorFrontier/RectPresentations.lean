import TensorFrontier.RectSchedule
import TensorFrontier.RectSquareHom
import TensorFrontier.CountingPlan

/-!
# The obstruction also applies to homomorphism presentations

There is no restriction on the number of summands, signs,
degrees or pattern sizes in these presentations. The model
`.circuit` refers to ordinary treewidth. Isolated vertices
are immaterial since they only multiply a term by a scalar.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open MvPolynomial
variable {I F : Type} [Field F] {n m : ℕ} {G : Pattern} {k : ℕ} {M : Model}

def hom (G : Pattern) (F : Type) [Field F] (n m : ℕ) : Poly F (Fin n) (Fin m) :=
  G.hom (fun i j => MvPolynomial.X (i,j))

def Span (M : Model) (k : ℕ) (P : Poly F (Fin n) (Fin m)) :=
  ∃ (J : Type) (_ : Fintype J) (H : J → Pattern) (z : J → F),
    P = ∑ j, C (z j) * hom (H j) F n m ∧ ∀ j, (H j).Width M k

def Representable {n m : I → ℕ} (M : Model) (P : Family (F := F) n m) :=
  ∃ k, ∀ i, Span M k (P i)

theorem hom_invariant {X Y : Counting.Table n m} (a : G.Width M k)
    (s : Counting.Indist (k+1) X Y) : G.hom X = G.hom Y := by
  have t := Pattern.Logic.eval_width (F := ℚ) a (Square.preserve s)
  have e (Z : Counting.Table n m) :
      Pattern.Logic.read ℚ (Square.square Z) (G.polynomial ℚ (n+m)) = G.hom Z := by
    rw [← Square.hom G Z]
    simp [Pattern.Logic.read,Pattern.polynomial,Pattern.hom]
  rw [e,e] at t
  exact t

variable [CharZero F]

theorem hom_eval (G : Pattern) (X : Counting.Table n m) :
    read F X (hom G F n m) = ((G.hom X : ℚ) : F) := by
  simp [hom,read,Pattern.hom]

theorem Span.agree {P : Poly F (Fin n) (Fin m)} (h : Span M k P)
    {X Y : Counting.Table n m} (s : Counting.Indist (k+1) X Y) :
    read F X P = read F Y P := by
  obtain ⟨J,inst,H,z,rfl,w⟩ := h
  rw [map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_mul,hom_eval,hom_eval,hom_invariant (w i) s]
  simp [read]

theorem Representable.width {n m : I → ℕ} {P : Family (F := F) n m} (h : Representable M P) :
    Bounded P := by
  obtain ⟨k,e⟩ := h
  exact ⟨k+1,fun i _ _ a => (e i).agree a⟩

theorem Biclique.obstruction {n m : I → ℕ} (t : ¬ Comparable n m)
    (F : Type) [Field F] [CharZero F] :
    let P := Biclique.test n m F
    SmallRigid P ∧ SmallOrbits P ∧ ¬ Bounded P ∧ ∀ M, ¬ Representable M P := by
  have h := Biclique.easy n m F
  have u : ¬ Bounded (Biclique.test n m F) := fun b => t (Biclique.necessary n m b)
  exact ⟨h,h.orbits,u,fun _ b => u b.width⟩

/-- Failure of the reverse implication of Theorem 1.1 of arXiv:2502.06740v4
when the two integer indices are unrestricted and size is measured in their sum. -/
theorem unrestricted :
    let P := Biclique.test (Prod.fst : ℕ × ℕ → ℕ) Prod.snd ℚ
    SmallRigid P ∧ SmallOrbits P ∧ ¬ Bounded P ∧ ¬ Representable .circuit P := by
  obtain ⟨a,b,c,d⟩ := Biclique.obstruction Biclique.all_pairs ℚ
  exact ⟨a,b,c,d .circuit⟩

end TensorFrontier.Hom.Rectangular
