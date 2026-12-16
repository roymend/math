import TensorFrontier.Pattern
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting injections into a disjoint union of copies

Fix the coarse symbol assigned to each vertex. Distinct vertices
carrying that symbol must use different copies. Choices in distinct
fibers are independent, giving a product of falling factorials.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

variable {A T R : Type}

abbrev copies (cap : T → ℕ) := Σ t, Fin (cap t)
abbrev lifts (cap : T → ℕ) (f : A → T) :=
  ∀ t, {i // f i = t} ↪ Fin (cap t)

variable {cap : T → ℕ} {f : A → T}

def value (c : lifts cap f) (a : A) : copies cap := ⟨f a,c (f a) ⟨a,rfl⟩⟩

theorem value_eq (c : lifts cap f) {a : A} {t : T} (h : f a = t) :
    value c a = ⟨t,c t ⟨a,h⟩⟩ := by subst t; rfl

theorem comp_inj {t : T} {u v : Fin (cap t)}
    (h : (⟨t,u⟩ : copies cap) = ⟨t,v⟩) : u = v := by
  cases h
  rfl

def encode (c : lifts cap f) : A ↪ copies cap where
  toFun := value c
  inj' := by
    intro a b h
    have q : f a = f b := congrArg Sigma.fst h
    have e := comp_inj ((value_eq c q).symm.trans h)
    exact congrArg Subtype.val ((c _).injective e)

theorem encode_inj : Function.Injective (encode (cap := cap) (f := f)) := by
  intro c d e
  funext t
  ext a
  have q : value c a.val = value d a.val := DFunLike.congr_fun e a.val
  rw [value_eq c a.property,value_eq d a.property] at q
  exact congrArg Fin.val (comp_inj q)

def labels (g : A ↪ copies cap) (a : A) := (g a).1

def get (z : copies cap) (t : T) (e : z.1 = t) : Fin (cap t) :=
  e ▸ z.2

theorem got (z : copies cap) (t : T) (e : z.1 = t) :
    (⟨t,get z t e⟩ : copies cap) = z := by subst t; rfl

def decode (g : A ↪ copies cap) (h : labels g = f) : lifts cap f :=
  fun t => {
    toFun := fun a => get (g a.val) t (by rw [← labels,h];exact a.property)
    inj' := by
      intro a b e
      apply Subtype.ext
      apply g.injective
      exact (got _ t _).symm.trans ((congrArg (Sigma.mk t) e).trans (got _ t _)) }

def liftEquiv (cap : T → ℕ) (f : A → T) :
    lifts cap f ≃ {g : A ↪ copies cap // labels g = f} where
  toFun c := ⟨encode c,rfl⟩
  invFun g := decode g.1 g.2
  left_inv c := by
    apply encode_inj
    apply Function.Embedding.ext
    intro a
    rfl
  right_inv g := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro a
    exact got _ _ _

variable [Fintype A] [Fintype T]

def multiplicity (cap : T → ℕ) (f : A → T) :=
  ∏ t, (cap t).descFactorial (tally f t)

theorem count_lifts (cap : T → ℕ) (f : A → T) :
    Fintype.card {g : A ↪ copies cap // labels g = f} = multiplicity cap f := by
  rw [← Fintype.card_congr (liftEquiv cap f)]
  simp only [lifts,Fintype.card_pi,Fintype.card_embedding_eq,Fintype.card_fin,
    multiplicity,tally]

theorem count_sum [CommSemiring R] (cap : T → ℕ) (w : (A → T) → R) :
    (∑ g : A ↪ copies cap, w (labels g)) = ∑ f, (multiplicity cap f : R) * w f := by
  rw [← Fintype.sum_fiberwise (labels (cap := cap)) (fun g => w (labels g))]
  refine sum_congr rfl fun f _ => ?_
  have e (g : {g : A ↪ copies cap // labels g = f}) : w (labels g.val) = w f :=
    congrArg w g.property
  simp_rw [e]
  rw [sum_const,card_univ,count_lifts,nsmul_eq_mul]

end TensorFrontier.Hom.Inj
