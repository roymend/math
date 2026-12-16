import TensorFrontier.Buckets
import TensorFrontier.ColoredWords

/-!
# Keeping a level of comparable fibers

Choose a bucket for the size of the first-coordinate fiber. A single
function on that coordinate then covers all required values on each
of the retained fibers, with at most three units of lost capacity.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k n q Q T B L r m : ℕ}

def rest (x : Word (k+1) q) : Word k q := fun i => x i.succ

def neighbors (A : Finset (Word (k+1) q)) (y : Word k q) : Finset (Fin q) :=
  univ.filter fun z => Fin.cons z y ∈ A

theorem neigh (A : Finset (Word (k+1) q)) (y : Word k q) (z : Fin q) :
    z ∈ neighbors A y ↔ Fin.cons z y ∈ A := by simp [neighbors]

theorem total_fibers (A : Finset (Word (k+1) q)) :
    A.card = ∑ y ∈ A.image rest, (neighbors A y).card := by
  rw [card_eq_sum_card_fiberwise (f := rest) (s := A) (t := A.image rest)
    (fun _ hx => mem_image_of_mem rest hx)]
  apply sum_congr rfl
  intro y _
  symm
  refine card_bij (fun z _ => Fin.cons z y) ?_ ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨(neigh ..).mp hz,?_⟩
    funext i
    simp [rest]
  · intro z _ u _ e
    simpa using congrFun e 0
  · intro x hx
    obtain ⟨h,rfl⟩ := mem_filter.mp hx
    have eq : Fin.cons (x 0) (rest x) = x := by
      funext i
      cases i using Fin.cases <;> simp [rest]
    exact ⟨x 0,(neigh ..).mpr (by rwa [eq]),eq⟩

theorem neigh_size {A : Finset (Word (k+1) q)} {y : Word k q}
    (h : y ∈ A.image rest) : 0 < (neighbors A y).card := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  apply card_pos.mpr
  refine ⟨x 0,(neigh ..).mpr ?_⟩
  have eq : Fin.cons (x 0) (rest x) = x := by
    funext i
    cases i using Fin.cases <;> simp [rest]
  rwa [eq]

theorem slice {A : Finset (Word (k+1) q)} (pos : A.Nonempty) (big : L+2 ≤ Q)
    (hq : q ≤ Q^(L+1)) :
    ∃ (Y : Finset (Word k q)) (a : ℕ), Y.Nonempty ∧ a ≤ L+1 ∧
      A.card ≤ Y.card*Q^(a+3) ∧
      ∀ y ∈ Y, 0 < (neighbors A y).card ∧ (a ≠ 0 → Q*Q^a ≤ (neighbors A y).card) := by
  let R := A.image rest
  let f := fun y => (neighbors A y).card
  let j := fun y => Nat.log Q (f y)
  have lower (y) (hy : y ∈ R) : Q^j y ≤ f y := Nat.pow_log_le_self _ (neigh_size hy).ne'
  let M := range (L+2)
  have toM : Set.MapsTo j R M := by
    intro y hy
    have g : f y ≤ q := by simpa using card_le_univ (neighbors A y)
    have le := (Nat.pow_le_pow_iff_right (by omega : 1 < Q)).mp ((lower y hy).trans (g.trans hq))
    exact mem_range.mpr (by omega)
  let Y := fun u => R.filter fun y => j y = u
  let weight := fun u => ∑ y ∈ Y u, f y
  have eq : A.card = ∑ u ∈ M, weight u := (total_fibers A).trans
    (sum_fiberwise_of_maps_to toM f).symm
  obtain ⟨b,hb,top⟩ := exists_max_image M weight (by simp [M])
  have bd : A.card ≤ Q * weight b := calc
    _ = _ := eq
    _ ≤ ∑ _ ∈ M, weight b := sum_le_sum top
    _ ≤ _ := by simp only [M,sum_const,card_range,smul_eq_mul];exact Nat.mul_le_mul_right _ big
  have ne : (Y b).Nonempty := by
    by_contra he
    simp [weight,not_nonempty_iff_eq_empty.mp he,card_pos.mpr pos |>.ne'] at bd
  have bl := mem_range.mp hb
  refine ⟨Y b,b-1,ne,by omega,bd.trans ?_,?_⟩
  · have upper : weight b ≤ (Y b).card*Q^(b+1) := by
      rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro y hy
      rw [← (mem_filter.mp hy).2]
      exact (Nat.lt_pow_succ_log_self (by omega : 1 < Q) (f y)).le
    apply (Nat.mul_le_mul_left Q upper).trans
    rw [mul_left_comm,← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  · intro y hy
    obtain ⟨h,e⟩ := mem_filter.mp hy
    refine ⟨neigh_size h,fun hn => ?_⟩
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b),← e]
    exact lower _ h


end TensorFrontier.Robust
