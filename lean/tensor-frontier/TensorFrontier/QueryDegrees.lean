import TensorFrontier.QueryPositions
import TensorFrontier.OccurrenceCopy

/-!
# Adding finite local data to each endpoint incidence
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {D B n : ℕ} {T : Type} [Fintype T] [Nonempty T]
variable (h : D * Fintype.card T ≤ B)

def countDegree (d : Fin D) : Fin B :=
  ⟨(d.val+1) * Fintype.card T - 1, by
    have e : (d.val+1)*Fintype.card T ≤ B := (Nat.mul_le_mul_right _ d.isLt).trans h
    have : 0 < Fintype.card T := Fintype.card_pos
    have p : 0 < (d.val+1)*Fintype.card T := by positivity
    omega⟩

def localIndex (d : Fin D) :
    Bounded.Rank d × T ≃ Bounded.Rank (countDegree h d) :=
  Fintype.equivOfCardEq (by
    have : 0 < Fintype.card T := Fintype.card_pos
    have p : 0 < (d.val+1)*Fintype.card T := by positivity
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simp only [countDegree]
    omega)

def widen (I A : Type) (δ : I → Fin D) :
    ((Σ i, Bounded.Rank (δ i)) × A × T) ≃
      (Σ p : I × A, Bounded.Rank (countDegree h (δ p.1))) where
  toFun
    | (⟨i,b⟩,a,t) => ⟨(i,a),localIndex h (δ i) (b,t)⟩
  invFun
    | ⟨(i,a),j⟩ => (⟨i,((localIndex h (δ i)).symm j).1⟩,a,((localIndex h (δ i)).symm j).2)
  left_inv := by
    rintro ⟨⟨i,b⟩,a,t⟩
    simp
  right_inv := by
    rintro ⟨⟨i,a⟩,j⟩
    simp

def indexAt (S : Endpoints D n) (A : Type) :
    (Fin n × A × T) ≃ (Σ p : Fin S.count × A, Bounded.Rank (countDegree h (S.degree p.1))) :=
  (prodCongr S.slots (Equiv.refl _)).trans (widen h _ _ S.degree)

theorem indexAt_apply (S : Endpoints D n) (A : Type) (e : Fin n) (x : A) (t : T) :
    indexAt h S A (e,x,t) =
    ⟨(S.site e,x),localIndex h (S.degree (S.site e)) ((S.slots e).2,t)⟩ := rfl

end TensorFrontier.Cubic.Parity.Projection
