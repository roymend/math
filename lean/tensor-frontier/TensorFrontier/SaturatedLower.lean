import TensorFrontier.SaturatedCost
import TensorFrontier.TypeObstruction
import TensorFrontier.MatchingLower

/-!
# A power lower bound on the deletion number implies circuit hardness

There is no slack assumption. Both dimensions may be fully occupied.
The threshold is uniform in the pattern and in the normalization.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open OAI.Computability.VPVNP PolynomiallyBounded MvPolynomial Robust Rainbow

theorem scale_threshold {D k q : ℕ} (hq : 1 ≤ q) (h : threshold D k 1 ≤ q) :
    threshold D k q ≤ q^2 := by
  have t : reserve k q ≤ reserve k 1 * q := by
    rw [reserve,reserve,add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) hq
  rw [pow_two]
  refine le_trans ?_ (Nat.mul_le_mul_right q h)
  unfold threshold
  rw [add_mul,mul_assoc,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left D (Nat.mul_le_mul_left D t))
    (Nat.mul_le_mul_left D (Nat.mul_le_mul_left D t))

variable {F : Type} [Field F] [CharZero F]

theorem lower (flats : Flats F) (D p a b : ℕ) :
    ∃ N, ∀ g ≥ N, ∀ (n m : ℕ) (M : Fin n → Fin m → Bool) (c : F), c ≠ 0 →
      (types M).card ≤ D → n+m ≤ g^p → ¬ Thin M g →
      ¬ Model.circuit.border (degree M) (a*(n+m)^b) (C c * polynomial M F) := by
  have h := PolynomiallyBounded.id.pow (3*p)
  obtain ⟨B,L,hL⟩ := absorb (estimate_poly (h.pow 2) ((const a).mul (h.pow b)))
  let k := parameter B
  have hk : 0 < k := by unfold k parameter;positivity
  obtain ⟨H,hH⟩ := hard_target flats B
  obtain ⟨N,hN⟩ := dyadic 2 (max (max (max H L) (Inj.threshold k))
    (threshold (limit D) k 1)) (by decide)
  refine ⟨N,fun g hg n m M c hc types_ok sz wide easy => ?_⟩
  obtain ⟨i,hi,lo,hi'⟩ := hN g hg
  simp only [max_le_iff] at hi
  let q := 2^i
  have pos : 0 < q := by unfold q; positivity
  have : NeZero q := ⟨pos.ne'⟩
  obtain ⟨l,r⟩ := type_bound types_ok
  have d := (scale_threshold (q := q) pos hi.2).trans lo
  obtain ⟨shape⟩ := (layout_or_thin k q l r).resolve_right (fun t => wide (t.larger d))
  have scale : n+m ≤ q^(3*p) := by
    rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left hi' _)
  have area : cells (Fin n) (Fin m) ≤ (q^(3*p))^2 := by
    simp only [cells,Fintype.card_prod,Fintype.card_fin,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨w,live,small⟩ := transfer shape hk hc hi.1.2 area
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_left scale b)) easy
  exact hH q hi.1.1.1 w live _ (hL q hi.1.1.2) small

end TensorFrontier.Hom.Inj.Saturated
