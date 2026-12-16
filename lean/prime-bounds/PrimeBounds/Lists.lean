import PrimeBounds.Extension

/-! # The two lists of simple products and their local prices -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}

namespace Twist

variable {R : Type} [Fintype R] [Nonempty R] [Fintype A]


structure Lists (R : Type) [Fintype R] (U : Four A → K) where
  l : R → A → K
  f : R → A → K
  k : R → A → K
  g : R → A → K
  d : R → R → K
  eqn : ∀ x w y z, U (x,w,y,z) =
    ∑ i, ∑ j, l i x * f i y * d i j * (k j w * g j z)

structure Labels (R : Type) [Fintype R] (T : Three A → K) where
  a : R → A → K
  b : R → A → K
  c : R → A → K
  eqn : ∀ x y z, T (x,y,z) = ∑ i, a i x * b i y * c i z

structure PolarLabels (R : Type) [Fintype R] (U : Four A → K) where
  a : R → A → A → K
  b : R → A → K
  c : R → A → K
  eqn : ∀ x w y z, polar U (x,w,y,z) = ∑ i, a i x w * b i y * c i z

variable {T : Three A → K} {U : Four A → K}

def rev (U : Four A → K) (x : Four A) : K := U (x.2.1,x.1,x.2.2.2,x.2.2.1)

def Lists.rev (H : Lists R U) : Lists R (Twist.rev U) where
  l := H.k
  f := H.g
  k := H.l
  g := H.f
  d i j := H.d j i
  eqn x w y z := by
    simp only [Twist.rev,H.eqn]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    ring

def Lists.tail (H : Lists R U) (i : R) (w z : A) : K := ∑ j, H.d i j * (H.k j w * H.g j z)

omit [Nonempty R] [Fintype A] in
theorem Lists.collect (H : Lists R U) (x w y z : A) :
    U (x,w,y,z) = ∑ i, H.l i x * H.f i y * H.tail i w z := by
  simp only [H.eqn,tail,Finset.mul_sum,mul_assoc]

variable (P : SpectralPlacementPrices K X)

theorem hflip (U : Four A → K) (p q y z : X) :
    h₄ P (flip U) p q y z = h₄ P U q p y z := by
  have : Nonempty X := ⟨p⟩
  let flipIndex (x : Four A) : Four A := (x.2.1,x.1,x.2.2)
  let e : Four A ≃ Four A := ⟨flipIndex,flipIndex,fun _ => rfl,fun _ => rfl⟩
  exact (table₄ P (flip U) p q y z).unique (((table₄ P U q p y z).relabel e).as
    (fun _ _ _ => and_left_comm) (fun _ => rfl))

theorem hrev (U : Four A → K) (p q y z : X) :
    h₄ P (rev U) p q z y = h₄ P U q p y z := by
  have : Nonempty X := ⟨p⟩
  let revIndex (x : Four A) : Four A := (x.2.1,x.1,x.2.2.2,x.2.2.1)
  let e : Four A ≃ Four A := ⟨revIndex,revIndex,fun _ => rfl,fun _ => rfl⟩
  apply (table₄ P (rev U) p q z y).unique
  apply ((table₄ P U q p y z).relabel e).as _ (fun _ => rfl)
  intro s a b
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [and_left_comm]
  exact and_congr Iff.rfl (and_congr Iff.rfl and_comm)

omit [Fintype A] in
theorem polar_rev (U : Four A → K) : polar (rev U) = rev (polar U) := rfl
omit [Fintype A] in
theorem polar_flip (U : Four A → K) : flip (polar U) = polar U := by
  funext x
  exact add_comm ..

theorem Labels.bound (H : Labels R T) (p y z : X) :
    h₃ P T p y z ≤ P.diagonal {p,y,z} * fee R := by
  have : Nonempty X := ⟨p⟩
  apply (table₃ P T p y z).bound (tripleCost P p y z R)
    (k:= fun x i => H.a i x.1 * H.b i x.2.1 * H.c i x.2.2)
  · refine Factors.mul (Factors.mul (site p ?_) (site y ?_)) (site z ?_)
    · intro a b i j h e
      dsimp only
      rw [h.1 rfl,e.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.2.1 rfl,e.2.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.2.2 rfl,e.2.2 rfl]
  · rintro ⟨x,y,z⟩
    simp [H.eqn]

theorem PolarLabels.bound (H : PolarLabels R U) (p y z : X) :
    h₄ P (polar U) p p y z ≤ P.diagonal {p,y,z} * fee R := by
  have : Nonempty X := ⟨p⟩
  apply (table₄ P (polar U) p p y z).bound (tripleCost P p y z R)
    (k:= fun x i => H.a i x.1 x.2.1 * H.b i x.2.2.1 * H.c i x.2.2.2)
  · refine Factors.mul (Factors.mul (site p ?_) (site y ?_)) (site z ?_)
    · intro a b i j h e
      dsimp only
      rw [h.1 rfl,h.2.1 rfl,e.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.2.2.1 rfl,e.2.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.2.2.2 rfl,e.2.2 rfl]
  · rintro ⟨x,w,y,z⟩
    simp [H.eqn]

theorem Lists.bound (H : Lists R U) (p q y z c : X) :
    h₄ P U p q y z ≤ (P.diagonal {y,p,c} + P.diagonal {z,q,c}) * fee R := by
  have : Nonempty X := ⟨p⟩
  rw [add_mul]
  apply (table₄ P U p q y z).bound ((tripleCost P y p c R).pair (tripleCost P z q c R))
    (k:= fun x i => H.l i.1 x.1 * H.f i.1 x.2.2.1 * H.d i.1 i.2 *
      (H.k i.2 x.2.1 * H.g i.2 x.2.2.2))
  · refine Factors.mul (Factors.mul (Factors.mul (site p ?_) (site y ?_)) (site c ?_))
      (Factors.mul (site q ?_) (site z ?_))
    · intro a b i j h e
      dsimp only
      rw [h.1 rfl,e.1.2.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.2.2.1 rfl,e.1.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [e.1.2.2 rfl,e.2.2.2 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.2.1 rfl,e.2.2.1 rfl]
    · intro a b i j h e
      dsimp only
      rw [h.2.2.2 rfl,e.2.1 rfl]
  · rintro ⟨x,w,y,z⟩
    simp [H.eqn,Fintype.sum_prod_type]

end Twist
end PrimeBounds
