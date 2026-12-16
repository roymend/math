import TensorFrontier.PermEvent
import TensorFrontier.RimRatio

/-!
# Selecting a permutation while avoiding all short cut descriptions

A description consists of one bit and a set of marks. Its length p
counts the marks. There are 38d possible positions. We use the
binomial estimate once for every length below d.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Amp

variable {U R : Type} [Fintype U] [Fintype R] {d p : ℕ}

abbrev Code (R : Type) := Bool × Finset R
def layer (R : Type) [Fintype R] (p : ℕ) : Finset (Code R) :=
  univ ×ˢ powersetCard p univ

theorem layer_card (hr : Fintype.card R = 38*d) :
    (layer R p).card = 2 * (38*d).choose p := by
  simp [layer,hr,card_powersetCard]

def Rare (d : ℕ) (f : Code R → Finset (Perm U)) :=
  ∀ z, z.2.card < d →
    (f z).card * (12*d).choose (3*(z.2.card+2)) ≤ Fintype.card (Perm U)

theorem group (hd : 100 ≤ d) (hr : Fintype.card R = 38*d)
    (f : Code R → Finset (Perm U)) (hf : Rare d f) (hp : p < d) :
    (((layer R p).biUnion f).card : ℝ) ≤
      1/512 * (19/20)^p * Fintype.card (Perm U) := by
  let m := (12*d).choose (3*(p+2))
  let t := Fintype.card (Perm U)
  have pos : 0 < m := Nat.choose_pos (by omega)
  have h : ((layer R p).biUnion f).card * m ≤ (layer R p).card * t := by
    refine (Nat.mul_le_mul_right m card_biUnion_le).trans ?_
    rw [sum_mul,← smul_eq_mul,← sum_const]
    refine sum_le_sum ?_
    intro z hz
    have a := (mem_powersetCard.mp (mem_product.mp hz).2).2
    simpa only [a] using hf z (a.trans_lt hp)
  have cast : (((layer R p).biUnion f).card : ℝ) * m ≤ (layer R p).card * (t:ℝ) := by
    exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by exact_mod_cast pos)
  rw [layer_card hr, Nat.cast_mul,Nat.cast_ofNat] at cast
  exact cast.trans ((mul_le_mul_of_nonneg_right (ratio hd hp) (Nat.cast_nonneg t)).trans_eq
    (by unfold m t; ring))

theorem series (d : ℕ) :
    (∑ p ∈ range d, (19/20 : ℝ)^p) ≤ 20 := by
  have e : (∑ p ∈ range d, (19/20 : ℝ)^p) + 20*(19/20)^d = 20 := by
    induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ,pow_succ]; linarith
  exact le_of_le_of_eq (le_add_of_nonneg_right (by positivity)) e

theorem avoid (hd : 100 ≤ d) (hr : Fintype.card R = 38*d)
    (f : Code R → Finset (Perm U)) (hf : Rare d f) :
    ∃ π, ∀ z, z.2.card < d → π ∉ f z := by
  let bad := (range d).biUnion (fun p => (layer R p).biUnion f)
  have u : (bad.card : ℝ) ≤ ∑ p ∈ range d, ((1/512:ℝ) * (19/20)^p * Fintype.card (Perm U)) := by
    refine le_trans (b := ∑ p ∈ range d, (((layer R p).biUnion f).card:ℝ)) ?_ ?_
    · exact_mod_cast (card_biUnion_le (s := range d) (t := fun p => (layer R p).biUnion f))
    exact sum_le_sum fun p hp => group hd hr f hf (mem_range.mp hp)
  rw [← sum_mul,← mul_sum] at u
  have v : (bad.card : ℝ) < Fintype.card (Perm U) := by
    refine u.trans_lt ?_
    have a : 1/512 * (∑ p ∈ range d, (19/20 : ℝ)^p) < 1 := by linarith [series d]
    exact (mul_lt_mul_of_pos_right a (Nat.cast_pos (α := ℝ) |>.mpr
      (Fintype.card_pos (α := Perm U)))).trans_eq (one_mul _)
  by_contra! h
  have full : bad = univ := by
    ext π
    obtain ⟨z,hz,k⟩ := h π
    exact iff_of_true (mem_biUnion.mpr ⟨_,mem_range.mpr hz,mem_biUnion.mpr
      ⟨z,by simp [layer],k⟩⟩) (mem_univ π)
  rw [full,card_univ] at v
  exact (lt_irrefl _ v)

end TensorFrontier.Cubic.Parity.Amp
