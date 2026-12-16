import TensorFrontier.GatePlans
import TensorFrontier.SymmetricLower

/-!
# The three orbit-size characterizations for square matrices

The forward implication uses the elementary support bound and the
expression expansion. The reverse implication constructs one symmetric
family with orbit bound (n+1)^(k+1), independently of pattern order,
number of terms or multiplicity of input wires.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open Pattern MvPolynomial OAI.Computability.VPVNP
variable {F : Type} [Field F] {n k d w : ℕ} {m : Model} {P : Pattern}

def Realizes (m : Model) (w : ℕ) (p : R F n) :=
  Provides m w (Indices.point n) (fun _ => p)

theorem point_bound (n : ℕ) (h : 1 ≤ w) : (Indices.point n).Bounded w :=
  Indices.bound _ (by change Fintype.card Unit ≤ w;simpa)

theorem Realizes.constant (m : Model) (h : 1 ≤ w) (c : F) :
    Realizes m w (n := n) (C c) := Provides.const _ (point_bound _ h) c

theorem Realizes.sum {I : Type} (h : 1 ≤ w) (z : I → R F n) (s : Finset I)
    (a : ∀ i ∈ s, Realizes m w (z i)) : Realizes m w (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (constant (n := n) m h (0:F))
  | @insert i s no ih =>
    rw [sum_insert no]
    exact Provides.add (a _ (mem_insert_self ..))
      (ih fun _ he => a _ (mem_insert_of_mem he)) (point_bound _ h)

theorem pattern_zero (m : Model) (P : Pattern) (h : 1 ≤ w) :
    Realizes m w (P.polynomial F 0) := by
  rcases isEmpty_or_nonempty P.E with e|e
  · have : IsEmpty P.L := ⟨fun x => isEmptyElim (P.left_surj x).choose⟩
    have : IsEmpty P.R := ⟨fun x => isEmptyElim (P.right_surj x).choose⟩
    simpa [polynomial,hom] using (Realizes.constant (n := 0) m h (1:F))
  · have : IsEmpty (P.L → Fin 0) := ⟨fun f => Fin.elim0 (f (P.left e.some))⟩
    simpa [polynomial,hom] using (Realizes.constant (n := 0) m h (0:F))

theorem pattern_upper (F : Type) [Field F] (n : ℕ) (plan : P.Width m k) :
    Realizes m (price n (k+1)) (P.polynomial F n) := by
  by_cases hn : n = 0
  · subst n;exact pattern_zero _ _ (price_pos ..)
  let f : P.V → Fin n := fun _ => ⟨0,Nat.pos_of_ne_zero hn⟩
  have c : Context m k (k+1) (univ : Finset P.V) ∅ :=
    ⟨by simp [boundary],by simp,by simp,by simp,by simp⟩
  let E : Finset P.V := ∅
  have emp : IsEmpty E := ⟨fun x => notMem_empty x.val x.property⟩
  let pick : Unit → Val E n := fun _ x => isEmptyElim x
  have inj : Function.Injective pick := fun _ _ _ => Subsingleton.elim _ _
  have move (π : Γ n) (u : Unit) :
      pick ((Indices.point n).move π u) = (keys n E).move π (pick u) :=
    Subsingleton.elim _ _
  have t := (context_table F f plan.plan c).pull (point_bound _ (price_pos ..)) pick move
    (fun _ => inj) (fun x => ⟨(),Subsingleton.elim _ x⟩)
  unfold Realizes
  convert t using 1
  funext u
  exact (value_full F _).symm

theorem presentation_upper {p : R F n} (h : Presented m k p) :
    Realizes m (price n (k+1)) p := by
  obtain ⟨I,inst,G,z,rfl,h⟩ := h
  apply Realizes.sum (price_pos ..)
  intro i _
  exact Provides.scale (pattern_upper F n (h i)) (point_bound _ (price_pos ..)) (z i)

theorem symmetric_of_representation {p : ∀ n, R F n} (h : Representable m p) :
    Symmetric m p := by
  obtain ⟨k,w⟩ := h
  refine ⟨fun n => price n (k+1),
    (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow (k+1),fun n => ?_⟩
  exact Provides.finish (presentation_upper (w n)) ()

theorem characterization [CharZero F] (m : Model) (p : ∀ n, R F n) :
    Symmetric m p ↔ Representable m p :=
  ⟨Symmetric.representable,symmetric_of_representation⟩


end TensorFrontier.Hom.Sym
