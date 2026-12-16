import TensorFrontier.Tallies
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Reduced bipartite multigraphs with named edge occurrences -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom

/-- Surjectivity discards isolated vertices. The empty graph is allowed. -/
structure Pattern where
  L : Type
  R : Type
  E : Type
  [fl : Fintype L]
  [fr : Fintype R]
  [fe : Fintype E]
  left : E → L
  right : E → R
  left_surj : Function.Surjective left
  right_surj : Function.Surjective right

attribute [instance] Pattern.fl Pattern.fr Pattern.fe

namespace Pattern
variable (G : Pattern)

abbrev l := Fintype.card G.L
abbrev r := Fintype.card G.R
abbrev deg := Fintype.card G.E

def Iso (H : Pattern) : Prop :=
  ∃ (x : G.L ≃ H.L) (y : G.R ≃ H.R) (z : G.E ≃ H.E),
    (∀ e, x (G.left e) = H.left (z e)) ∧ (∀ e, y (G.right e) = H.right (z e))

def flip : Pattern where
  L := G.R
  R := G.L
  E := G.E
  left := G.right
  right := G.left
  left_surj := G.right_surj
  right_surj := G.left_surj

theorem iso_flip {H : Pattern} : G.flip.Iso H.flip ↔ G.Iso H := by
  constructor <;> rintro ⟨x,y,z,hx,hy⟩ <;> exact ⟨y,x,z,hy,hx⟩

variable {A B K : Type}

def key (x : G.L → A) (y : G.R → B) (e : G.E) := (x (G.left e), y (G.right e))
def tags (x : G.L → A) (y : G.R → B) := tally (G.key x y)

variable [Fintype A] [Fintype B] [CommSemiring K]

def hom (X : A → B → K) : K :=
  ∑ x : G.L → A, ∑ y : G.R → B, ∏ e, X (x (G.left e)) (y (G.right e))

theorem flip_hom (X : A → B → K) :
    G.flip.hom (fun b a => X a b) = G.hom X := by
  rw [hom,hom,sum_comm]
  rfl

variable (K) in
def polynomial (n : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  G.hom (fun i j => MvPolynomial.X (i,j))

theorem eval_hom {F : Type} [CommSemiring F] (n : ℕ) (f : F →+* K) (X : Fin n → Fin n → K) :
    MvPolynomial.eval₂ f (fun p => X p.1 p.2) (G.polynomial F n) = G.hom X := by
  simp only [polynomial,hom,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_prod,MvPolynomial.eval₂_X]

end Pattern

variable {T : Type}

def Reduced (G : T → Pattern) : Prop := ∀ i j, (G i).Iso (G j) → i = j

theorem Reduced.flip {G : T → Pattern} (h : Reduced G) : Reduced (fun i => (G i).flip) :=
  fun i j e => h i j ((G i).iso_flip.mp e)

variable {A B K : Type} [Fintype T] [Fintype A] [Fintype B] [CommSemiring K]

def combination (G : T → Pattern) (c : T → K) (X : A → B → K) : K :=
  ∑ i, c i * (G i).hom X

def source (G : T → Pattern) (c : T → K) (n : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  ∑ i, MvPolynomial.C (c i) * (G i).polynomial K n

theorem eval_source {F : Type} [CommSemiring F] (G : T → Pattern) (c : T → F) (n : ℕ)
    (f : F →+* K) (X : Fin n → Fin n → K) :
    MvPolynomial.eval₂ f (fun p => X p.1 p.2) (source G c n) = combination G (f ∘ c) X := by
  simp only [source,combination,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,
    Pattern.eval_hom,Function.comp_apply]

end TensorFrontier.Hom
