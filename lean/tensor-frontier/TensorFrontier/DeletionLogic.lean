import TensorFrontier.DeletionProfiles
import TensorFrontier.TransposeLogic
import TensorFrontier.TypeObstruction

/-!
# Counting-width criterion for Boolean matrices of bounded type count

The test allows arbitrary aspect ratios and arbitrary isolated vertices.
The sufficient direction has no hypothesis on the number of types.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open Counting.Play
variable {n m d : ℕ} {M : Fin n → Fin m → Bool} {U : Finset (Fin n)} {V : Finset (Fin m)}

theorem row_logic (h : RowOnly M U V) (size : U.card + V.card + 1 < d) :
    Counting.WidthLE d (calculate M) := by
  intro X Y eq
  rw [calculate,calculate,expand M X U V h,expand M Y U V h]
  have countL : Fintype.card ↥U = U.card := Fintype.card_coe _
  have countR : Fintype.card ↥V = V.card := Fintype.card_coe _
  obtain ⟨p,b⟩ := (left X Y d).injections Sum.inl_injective ↥U (Counting.Play.initial eq)
    (by rw [card_empty];omega)
  refine Fintype.sum_equiv p _ _ fun x => ?_
  obtain ⟨T,e,f,r,le,_,l⟩ := b x
  rw [card_empty] at le
  obtain ⟨q,w⟩ := (right X Y d).injections Sum.inr_injective ↥V r (by omega)
  refine Fintype.sum_equiv q _ _ fun y => ?_
  obtain ⟨W,g,j,s,v,z,t⟩ := w y
  obtain ⟨u,a,c⟩ := row_pairs s (by omega) (l.larger z) t
  obtain ⟨v',e',f'⟩ := read_cols s (by omega) (l.larger z) t
  exact branch_match M u a c v' e' f'

theorem thin_logic {t : ℕ} (h : Thin M t) (a : ℚ) :
    Counting.WidthLE (t+2) (fun X => a * calculate M X) := by
  obtain ⟨I,J,b,e⟩ := h
  intro X Y agree
  apply congrArg (a * ·)
  rcases e with r|c
  · exact row_logic r (by omega : I.card+J.card+1 < t+2) _ _ agree
  rw [calculate,calculate,transpose M X,transpose M Y]
  exact row_logic c (by omega : J.card+I.card+1 < t+2) _ _ agree.flip

structure Series (I : Type) where
  n : I → ℕ
  m : I → ℕ
  matrix : ∀ i, Fin (n i) → Fin (m i) → Bool

namespace Series
variable {I : Type} (P : Series I)

def size (i : I) := P.n i + P.m i

def poly {F : Type} [Field F] (c : I → F) (i : I) :=
  MvPolynomial.C (c i) * polynomial (P.matrix i) F

def FewTypes := ∃ D, ∀ i, (types (P.matrix i)).card ≤ D
def Deletions := ∃ t, ∀ i, Thin (P.matrix i) t
def Logical (a : I → ℚ) := ∃ d, ∀ i,
  Counting.WidthLE d (fun X => a i * calculate (P.matrix i) X)

variable {P}

theorem Deletions.logical (h : P.Deletions) (a : I → ℚ) : P.Logical a := by
  obtain ⟨t,e⟩ := h
  exact ⟨t+2,fun i => thin_logic (e i) (a i)⟩

theorem logic {a : I → ℚ} (few : P.FewTypes) (ha : ∀ i, a i ≠ 0) :
    P.Logical a ↔ P.Deletions := by
  refine ⟨?_,fun h => h.logical a⟩
  obtain ⟨D,b⟩ := few
  rintro ⟨d,w⟩
  exact ⟨forced D d,fun i => counting_forces_deletion (b i) (ha i) (w i)⟩

end Series

end TensorFrontier.Hom.Inj.Saturated
