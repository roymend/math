import TensorFrontier.TagPolynomial

/-! # Host positions and their cardinality -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)

abbrev Pos := (Σ b, Aux (D.role b)) × Fin D.extra

def slotsUsed :=
  (D.ordinary + (Fintype.card D.S.V * D.q^3 + Fintype.card D.S.E * (D.q * D.serial))
    * 2^Fintype.card D.S.Key) * D.extra

theorem positions_le : Fintype.card D.Pos ≤ D.slotsUsed := by
  rw [slotsUsed,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,Fintype.sum_sum_type]
  apply Nat.mul_le_mul_right
  have h : ∑ i : Fin D.ordinary, Fintype.card (Aux (D.role (.inl i))) = D.ordinary := by
    trans ∑ _ : Fin D.ordinary, (1:ℕ)
    · exact sum_congr rfl fun i _ => aux_plain D.S
    · simp
  rw [h]
  apply Nat.add_le_add_left
  have ht : Fintype.card (Σ u, D.Tuple u) ≤ Fintype.card D.S.V * D.q^3 := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : D.S.V, D.q^3 := sum_le_sum fun u _ => by
        rw [Fintype.card_fun]
        exact Nat.pow_le_pow_right Fintype.card_pos (D.S.regular.degree u)
      _ = _ := by simp
  apply (sum_le_sum (s := univ) fun i _ => aux_le _).trans
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ht _)

variable {P : Pattern}

abbrev Bits (x : P.V → D.Base) := ∀ v, Aux (D.role (x v))

def place (x : P.V → D.Base) (z : D.Bits x) (y : P.V → Fin D.extra) (v : P.V) :
    D.Pos := (⟨x v,z v⟩,y v)

def placements (P : Pattern) :
    (Σ x : P.V → D.Base, (D.Bits x × (P.V → Fin D.extra))) ≃ (P.V → D.Pos) where
  toFun q := D.place q.1 q.2.1 q.2.2
  invFun f := ⟨fun v => (f v).1.1, (fun v => (f v).1.2), (fun v => (f v).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem position_sum {R : Type} [AddCommMonoid R] (f : (P.V → D.Pos) → R) :
    ∑ j, f j = ∑ x, ∑ z, ∑ y, f (D.place x z y) := by
  rw [← (D.placements P).sum_comp f,Fintype.sum_sigma]
  simp_rw [Fintype.sum_prod_type]
  rfl

end Kit
end TensorFrontier.Hom
