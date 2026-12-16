import TensorFrontier.SupportImages
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# An elementary support bound for objects with small witnesses

Inside a pointwise stabilizer, any failure of invariance can be
certified by boundedly many additional names. Repeating this test
doubles the orbit at each step. Once a small support exists, moving
its names gives a binomial lower bound. No subgroup classification
or quantitative small-index theorem is needed.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

theorem budget (b c : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∃ j : ℕ,
    (c+1)*j + (c+1)*j < n ∧ n^b < j.choose (b+1) := by
  let d := 2*(c+1)+1
  let a := (b+1).factorial * (2*d)^b + 2*b + 2
  have hd : 0 < d := Nat.succ_pos _
  refine ⟨d*a,fun n hn => ?_⟩
  let j := n/d
  have high : a ≤ j := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
  have low : d*j ≤ n := Nat.mul_div_le n d
  have up : n < d*(j+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have jpos : 0 < j := by dsimp [a] at high; omega
  refine ⟨j,?_,?_⟩
  · unfold d at low
    rw [add_mul,one_mul,mul_assoc] at low
    omega
  let z := j+1-(b+1)
  have est : n ≤ 2*d*z := by
    rw [mul_comm 2,mul_assoc]
    exact up.le.trans (Nat.mul_le_mul_left _ (by unfold z; unfold a at high; omega))
  have h : (b+1).factorial * (2*d)^b < z := by unfold z; unfold a at high; omega
  apply Nat.lt_of_mul_lt_mul_left (a := (b+1).factorial)
  calc
    _ ≤ (b+1).factorial * (2*d*z)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left est _)
    _ = ((b+1).factorial * (2*d)^b) * z^b := by rw [mul_pow,mul_assoc]
    _ < z * z^b := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by omega))
    _ = z^(b+1) := (pow_succ' z b).symm
    _ ≤ j.descFactorial (b+1) := Nat.pow_sub_le_descFactorial ..
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose ..

namespace Action
variable {n : ℕ} {S T U : Finset (Name n)} {i j : Name n} {π ρ : Γ n}
variable {α : Type} {A : Action n α} {x : α}

variable {b c : ℕ}

/-- A data difference persists under independent perturbations fixing
at most c names on the two sides of the comparison. -/
def Distinguishable (A : Action n α) (c : ℕ) (x : α) :=
  ∀ π, A.move π x ≠ x → ∃ U : Finset (Name n), U.card ≤ c ∧
    ∀ σ τ, Fixes U σ → Fixes U τ → A.move σ x ≠ A.move (π*τ) x

theorem Distinguishable.double (h : A.Distinguishable c x)
    (no : ¬ A.Supports S x) :
    ∃ T : Finset (Name n), T.card ≤ S.card+c ∧
      2 * (A.orbit T x).card ≤ (A.orbit S x).card := by
  unfold Supports at no
  push Not at no
  obtain ⟨π,hπ,e⟩ := no
  obtain ⟨U,small,sep⟩ := h π e
  let T := S ∪ U
  have sl : S ⊆ T := subset_union_left
  have ul : U ⊆ T := subset_union_right
  let Z := A.orbit T x
  have ds : Disjoint Z (Z.image (A.move π)) := by
    rw [disjoint_left]
    intro y hy hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    obtain ⟨σ,hs,eq⟩ := mem_orbit.mp hy
    obtain ⟨τ,ht,rfl⟩ := mem_orbit.mp hz
    exact sep σ τ (hs.sub ul) (ht.sub ul) (eq.trans (A.mul _ _ _).symm)
  have sub : Z ∪ Z.image (A.move π) ⊆ A.orbit S x := by
    apply union_subset (A.smaller sl x)
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨τ,ht,rfl⟩ := mem_orbit.mp hz
    exact mem_orbit.mpr ⟨π*τ,hπ.mul (ht.sub sl),A.mul ..⟩
  refine ⟨T,(card_union_le ..).trans (Nat.add_le_add_left small _),?_⟩
  have hs := card_le_card sub
  rw [card_union_of_disjoint ds,card_image_of_injective _ (A.inj π),← two_mul] at hs
  exact hs

theorem Distinguishable.grow (a : A.Least S x) (h : A.Distinguishable c x)
    (j : ℕ) (big : T.card + c*j < S.card) : 2^j ≤ (A.orbit T x).card := by
  induction j generalizing T with
  | zero => exact card_pos.mpr ⟨_,A.self T x⟩
  | succ j ih =>
    rw [Nat.mul_succ] at big
    obtain ⟨U,bound,twice⟩ := h.double (S := T) (fun hT => by
      have := a.min _ hT
      omega)
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 (ih (T := U) (by omega))).trans twice

theorem support_bound (b c : ℕ) : ∃ N, ∀ n ≥ N, ∀ {α : Type} (A : Action n α) x,
    A.Distinguishable c x → (A.orbit ∅ x).card ≤ n^b → (A.names x).card ≤ 2*b := by
  obtain ⟨N,budget⟩ := budget b c
  refine ⟨N,fun n hn α A x h orb => ?_⟩
  obtain ⟨j,num,more⟩ := budget n hn
  let S := A.names x
  have a : A.Least S x := A.least_names x
  have size : S.card ≤ c*j := by
    by_contra! big
    have lo := h.grow a j (T := ∅) (by simp [big])
    exact more.not_ge ((Nat.choose_le_two_pow ..).trans (lo.trans orb))
  rw [add_mul,one_mul] at num
  have each (t : Bool) : (onSide S t).card ≤ b := by
    by_contra! huge
    have le := a.images (b := t) (r := b+1) (by omega) huge
    exact more.not_ge ((Nat.choose_le_choose _ (show j ≤ n-S.card by omega)).trans (le.trans orb))
  change S.card ≤ _
  have := split_side S
  have := each true
  have := each false
  omega

end Action

end TensorFrontier.Hom.Sym
