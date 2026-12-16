import TensorFrontier.ExpressionGraph
import TensorFrontier.FragmentClosed
import TensorFrontier.CircuitExpansion
import TensorFrontier.Representations

/-!
# From polynomial orbit size to bounded-width homomorphism sums

The hard direction of the characterizations of symVF, symVBP and symVP
for square matrices in characteristic zero. The size of a competing
homomorphism expression is unrestricted. The orbit bound also need not
control the total number of gates.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {i j : Name n} {f g : Term F n} {p q : R F n}

theorem single_presentation {G : Pattern} (w : G.Width m k) :
    Presented m k (G.polynomial F n) := by
  refine ⟨Unit,inferInstance,fun _ => G,fun _ => 1,?_,fun _ => w⟩
  simp [source]

theorem scale_presentation (a : Presented m k p) (c : F) :
    Presented m k (C c * p) := by
  obtain ⟨I,inst,G,z,rfl,w⟩ := a
  exact ⟨I,inst,G,fun i => c*z i,by simp [source,Finset.mul_sum,mul_assoc],w⟩

theorem add_presentation (a : Presented m k p) (b : Presented m k q) :
    Presented m k (p+q) := by
  obtain ⟨I,i,G,z,rfl,w⟩ := a
  obtain ⟨J,j,H,t,rfl,d⟩ := b
  refine ⟨I ⊕ J,inferInstance,Sum.elim G H,Sum.elim z t,?_,?_⟩
  · simp [source,Fintype.sum_sum_type]
  rintro (x|y)
  · exact w x
  · exact d y

theorem Expansion.presented (h : Expansion m k ∅ f) (a : Assign n) :
    Presented m k (f a) := by
  induction h with
  | basic b =>
    rw [Fragment.pattern_value b.uses]
    exact single_presentation (Fragment.closed_width b)
  | add _ _ l r => exact add_presentation l r
  | scale c _ i => exact scale_presentation i c

theorem Described.presented (h : Described m k ∅ p) : Presented m k p := by
  obtain ⟨f,e,rfl⟩ := h
  exact e.graphs.presented _

variable [CharZero F]

theorem DAG.unrestricted (D : DAG F n) (kind : D.Kind m) : Described m (2*n+2) ∅ (D.val D.root) := by
  let N := 2*n+2
  have size : (univ : Finset (Name n)).card = 2*n := by simp [Name]
  have every (g : D.G) : Scoped m N univ (D.val g) := by
    induction g using D.induction with
    | step g ih =>
      apply at_gate kind (by rw [size])
      · intro π hπ
        have eq : π = 1 := by
          funext b
          apply Equiv.ext
          intro j
          exact congrArg Prod.snd (hπ (b,j) (mem_univ _))
        rw [eq,Action.one]
      exact fun h hh => ⟨univ,Subset.rfl,by unfold N;omega,ih h hh⟩
  have fixed : (moves F n).Supports ∅ (D.val D.root) := by
    intro π _
    rw [← D.val_move,D.output]
  have t := (every D.root).average (empty_subset _) (by unfold N;omega)
  rw [avg_fixed fixed] at t
  simpa [Scoped,budgetAt,N] using t

theorem Symmetric.representable {P : ∀ n, R F n} (h : Symmetric m P) :
    Representable m P := by
  obtain ⟨k,N,tail⟩ := h.expanded
  obtain ⟨s,_,body⟩ := h
  refine ⟨max k (2*N+2),fun n => ?_⟩
  apply Described.presented
  by_cases big : N ≤ n
  · exact (tail n big).extend (le_max_left ..) Subset.rfl
  obtain ⟨D,kind,_,eq⟩ := body n
  rw [← eq]
  exact (D.unrestricted kind).extend (by omega) Subset.rfl

end TensorFrontier.Hom.Sym
