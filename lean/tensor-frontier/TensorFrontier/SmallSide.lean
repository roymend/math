import TensorFrontier.ColumnMaps
import Mathlib.Algebra.CharZero.Infinite
import TensorFrontier.GenericField
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Independence when either side is small

The larger side is unrestricted. A different small side is allowed in
each pattern. All statements in this file are proved over the indicated
characteristic-zero field without a paper hypothesis.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Moments Column

variable {T F : Type} [Fintype T] [Field F] [CharZero F] {m k b t D : ℕ}
    {G : T → Pattern} {c : T → F}

theorem columns {L : Type} [Field L] [Algebra F L] [CharZero L] [IsAlgClosed L]
    (rich : Rich F L) (hG : Reduced G) {w : T → L} (hw : ∀ i, w i ≠ 0)
    (hD : ∀ i, (G i).deg ≤ D) (hm : 0 < m) (hk : k ≤ m)
    (hx : ∃ i, b ≤ (G i).l) (bound : ∀ i, b ≤ (G i).l → (G i).r ≤ k)
    (size : Fintype.card T * m^k ≤ 2^t) (room : cost t 0 + b ≤ m) :
    ∃ X : Fin m → Fin m → L, combination G w X ≠ 0 := by
  let S := high G m b
  have len (x) (h : x ∈ S) : b ≤ length (exponent hD x) := by
    rw [degree]
    exact (high_iff _).mp h
  have short (x) (h : x ∈ Sᶜ) : length (exponent hD x) < b := by
    rw [degree]
    exact lt_of_not_ge fun e => mem_compl.mp h ((high_iff _).mpr e)
  have hit := protected_coeff hG hw hD hx (fun i hi => (bound i hi).trans hk)
  obtain ⟨x,ne⟩ := collected_nonzero rich (vectorOrders m D)
    ((count_high hm bound).trans size) len hit Sᶜ short room
  refine ⟨Pattern.rowTest D x, ?_⟩
  rw [regroup hD]
  unfold value at ne ⊢
  rw [sum_add_sum_compl] at ne
  exact ne

private theorem field_test (hG : Reduced G) (hc : ∀ i, c i ≠ 0)
    (hD : ∀ i, (G i).deg ≤ D) (hm : 0 < m) (hk : k ≤ m)
    (hx : ∃ i, b ≤ (G i).l) (bound : ∀ i, b ≤ (G i).l → (G i).r ≤ k)
    (size : Fintype.card T * m^k ≤ 2^t) (room : cost t 0 + b ≤ m) :
    ∃ X : Fin m → Fin m → F, combination G c X ≠ 0 := by
  let f := algebraMap F (Generic F)
  have hw : ∀ i, (f ∘ c) i ≠ 0 := fun i => (map_ne_zero_iff _ f.injective).mpr (hc i)
  obtain ⟨X,hX⟩ := columns (generic_rich F) hG hw hD hm hk hx bound size room
  by_contra! no
  have hz : source G c m = 0 := by
    apply MvPolynomial.funext
    intro u
    have e := eval_source G c m (RingHom.id F) (fun i j => u (i,j))
    rw [MvPolynomial.eval₂_id] at e
    rw [map_zero, ← no (fun i j => u (i,j))]
    exact e
  apply hX
  rw [← eval_source, hz,MvPolynomial.eval₂_zero]

/-- A nonempty reduced signed list with one small side per pattern can
be separated on an m by m matrix. Here t may be any natural number
with 2^t at least the number of patterns times m^k. -/
theorem small_side [Nonempty T] (hG : Reduced G) (hc : ∀ i, c i ≠ 0)
    (bound : ∀ i, min (G i).l (G i).r ≤ k)
    (size : Fintype.card T * m^k ≤ 2^t) (room : cost t 0 + (k+1) ≤ m) :
    ∃ X : Fin m → Fin m → F, combination G c X ≠ 0 := by
  let D := ∑ i, (G i).deg
  have hD (i) : (G i).deg ≤ D := single_le_sum (f := fun j => (G j).deg)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_cases h : ∃ i, k+1 ≤ (G i).l
  · apply field_test hG hc hD (by omega) (by omega) h _ size room
    intro i hi
    have := bound i
    omega
  by_cases h' : ∃ i, k+1 ≤ (G i).r
  · obtain ⟨X,hX⟩ := field_test hG.flip hc (D := D) (fun i => hD i)
      (by omega) (by omega) h' (by
        intro i hi
        exact Nat.le_of_not_lt fun he => h ⟨i,he⟩) size room
    refine ⟨fun i j => X j i, ?_⟩
    have he : combination (fun i => (G i).flip) c X =
        combination G c (fun i j => X j i) :=
      sum_congr rfl fun i _ => congrArg (c i * ·) ((G i).flip_hom (fun a b => X b a))
    exact he ▸ hX
  · obtain ⟨i⟩ := ‹Nonempty T›
    exact field_test hG hc hD (by omega) (by omega) ⟨i,Nat.zero_le _⟩
      (fun j _ => Nat.le_of_not_lt fun he => h' ⟨j,he⟩) size (by omega)

/-- Also allow zero coefficients, with the size and shape requirements
only on the remaining support except for the harmless cardinal bound. -/
theorem small_side_support (hG : Reduced G) (hc : ∃ i, c i ≠ 0)
    (bound : ∀ i, c i ≠ 0 → min (G i).l (G i).r ≤ k)
    (size : Fintype.card T * m^k ≤ 2^t) (room : cost t 0 + (k+1) ≤ m) :
    ∃ X : Fin m → Fin m → F, combination G c X ≠ 0 := by
  let I := {i : T // c i ≠ 0}
  have : Nonempty I := hc.elim fun i hi => ⟨⟨i,hi⟩⟩
  have sub : Reduced (fun i : I => G i.val) := fun i j e => Subtype.ext (hG _ _ e)
  have count : Fintype.card I ≤ Fintype.card T :=
    Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
  obtain ⟨X,hX⟩ := small_side sub (c := fun i => c i.val) (fun i => i.property)
    (fun i => bound i.val i.property) ((Nat.mul_le_mul_right _ count).trans size) room
  refine ⟨X,fun h => hX ?_⟩
  rw [combination,← Fintype.sum_subtype_add_sum_subtype (fun i => c i ≠ 0)] at h
  have e : (∑ i : {i // ¬ c i ≠ 0}, c i.val * (G i.val).hom X) = 0 :=
    sum_eq_zero fun i _ => by simp [not_not.mp i.property]
  rw [e,add_zero] at h
  exact h


end TensorFrontier.Hom
