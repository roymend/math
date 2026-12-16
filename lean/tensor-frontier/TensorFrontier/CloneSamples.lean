import TensorFrontier.ClonePolynomial

/-!
# Projecting to a prescribed number of active vertices and occupied labels

The same two-dimensional grid of hosts works for every assignment
of a pattern side. An assignment with too many distinct active labels
receives coefficient zero.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open Polynomial
variable {A T F : Type} [Fintype A] [Fintype T] [Field F]
variable {k s n : ℕ}

def grid (a s : ℕ) := range (a+1) ×ˢ range (s+1)

theorem grid_size (a s : ℕ) : (grid a s).card = (a+1)*(s+1) := by simp [grid]

def capacity (T : Type) (p : ℕ × ℕ) : Option T → ℕ
  | none => p.1
  | some _ => p.2

theorem size (T : Type) [Fintype T] (a : ℕ)
    (room : a + s * Fintype.card T ≤ n) (p : ℕ × ℕ) (hp : p ∈ grid a s) :
    Fintype.card (copies (capacity T p)) ≤ Fintype.card (Fin n) := by
  simp only [grid,mem_product,mem_range,Nat.lt_succ_iff] at hp
  unfold copies
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_option]
  change p.1 + (∑ _ : T, p.2) ≤ n
  rw [sum_const,card_univ,smul_eq_mul]
  rw [mul_comm]
  exact (Nat.add_le_add hp.1 (Nat.mul_le_mul_right _ hp.2)).trans room

def factor (F : Type) [Field F] (k s : ℕ) (f : A → Option T) : F :=
  if active f = s then (pool F f).coeff k else 0

theorem factor_exact (F : Type) [Field F] (f : A → Option T) (h : k ≤ (used f).card) :
    factor F k s f =
      if active f = s ∧ (used f).card = k then (-1:F)^(s-k) * ways f else 0 := by
  rw [factor,pool_leading f h]
  by_cases p : active f = s <;> simp [p]

theorem multiplicity_eq (F : Type) [Field F] (f : A → Option T) (u m : ℕ) :
    (multiplicity (capacity T (u,m)) f : F) =
      (u.descFactorial (tally f none) : F) * (pool F f).eval (m:F) := by
  simp [multiplicity,Fintype.prod_option,capacity,pool_eval]

theorem selectors (F : Type) [Field F] [CharZero F] (A T : Type) [Fintype A] [Fintype T]
    (k s : ℕ) (h : s ≤ Fintype.card A) :
    ∃ w : ℕ × ℕ → F, ∀ f : A → Option T,
      (∑ p ∈ grid (Fintype.card A) s, w p * (multiplicity (capacity T p) f : F)) =
        factor F k s f := by
  let a := Fintype.card A
  obtain ⟨c,hc⟩ := falling_samples F a (a-s) (Nat.sub_le _ _)
  obtain ⟨d,hd⟩ := integer_samples F s k
  refine ⟨fun p => c p.1 * d p.2,fun f => ?_⟩
  rw [grid,sum_product]
  have p (u m : ℕ) :
      c u * d m * (multiplicity (capacity T (u,m)) f : F) =
      c u * (u.descFactorial (tally f none) : F) * (d m * (pool F f).eval (m : F)) := by
    rw [multiplicity_eq]; ring
  simp only [p,← mul_sum,← sum_mul]
  rw [hc]
  have q : tally f none + active f = a := active_sum f
  have e : tally f none = a-s ↔ active f = s := by unfold a at *;omega
  simp only [e,factor]
  split
  next r => rw [one_mul,hd _ ((pool_degree _ _).trans r.le)]
  · rw [zero_mul]

end TensorFrontier.Hom.Inj
