import TensorFrontier.Reach
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# The first affected coefficient of a product

Appending a scaled tuple sends each moment of order a to u + v t^a.
Looking at the least order present differentiates in exactly that one
formal variable.
-/
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {J : Type} [Fintype J] {L : Type} [Field L]

def length (d : J → ℕ) : ℕ := ∑ j, d j
def drop (b : J) (d : J → ℕ) : J → ℕ := fun j => if j = b then d j - 1 else d j
def term {R : Type} [CommSemiring R] (d : J → ℕ) (u : J → R) : R := ∏ j, u j ^ d j

omit [Fintype J] in
theorem restore {b : J} {d : J → ℕ} (h : 0 < d b) :
    drop b d + Pi.single b 1 = d := by
  ext j
  simp only [drop, Pi.add_apply, Pi.single_apply]
  split <;> grind

omit [Fintype J] in
theorem drop_inj {b : J} {d e : J → ℕ} (h : 0 < d b) (g : 0 < e b)
    (he : drop b d = drop b e) : d = e := by
  exact (restore h).symm.trans ((congrArg (· + Pi.single b 1) he).trans (restore g))

theorem drop_length {b : J} {d : J → ℕ} (h : 0 < d b) :
    length (drop b d) + 1 = length d := by
  have h' := congrArg length (restore h)
  simpa [length,sum_add_distrib,Pi.single_apply] using h'

theorem term_add {R : Type} [CommSemiring R] (d e : J → ℕ) (u : J → R) :
    term (d+e) u = term d u * term e u := by
  simp only [term,Pi.add_apply,pow_add,prod_mul_distrib]

theorem remove {R : Type} [CommSemiring R] {b : J} {d : J → ℕ} (h : 0 < d b) (u : J → R) :
    term d u = u b * term (drop b d) u := by
  have e : term (Pi.single b 1) u = u b := by
    rw [term,prod_eq_single b]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  exact (congrArg (fun w => term w u) (restore h)).symm.trans
    (by rw [term_add,e,mul_comm])

def line (a : Orders J) (u v : J → L) (j : J) : Polynomial L :=
  C (u j) + C (v j) * X^(a j)

theorem line_term (a : Orders J) (u v : J → L) (d : J → ℕ) (t : L) :
    (term d (line a u v)).eval t = term d (u + fun j => v j * t ^ a j) := by
  simp only [term, line, eval_prod,eval_pow,eval_add,eval_mul,eval_C,eval_X,Pi.add_apply]

theorem term_zero_coeff (a : Orders J) (u v : J → L) (d : J → ℕ) :
    (term d (line a u v)).coeff 0 = term d u := by
  rw [coeff_zero_eq_eval_zero,line_term]
  have e : (fun j => v j * (0:L) ^ a j) = 0 := funext fun j => by
    simp [zero_pow (a.pos j).ne']
  rw [e,add_zero]

omit [Fintype J] in
private theorem multiply (a : Orders J) (u v : J → L) (P : Polynomial L)
    (i b : J) (h : a b ≤ a i) :
    (line a u v i * P).coeff (a b) =
      u i * P.coeff (a b) + (if i = b then v b * P.coeff 0 else 0) := by
  rw [line,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases e : i = b
  · simp [e]
  · have hl : ¬a i ≤ a b := fun hh => e (a.inj (le_antisymm hh h))
    simp [e,hl]

theorem first_coeff (a : Orders J) (u v : J → L) (b : J) (d : J → ℕ)
    (h : ∀ j, 0 < d j → a b ≤ a j) :
    (term d (line a u v)).coeff (a b) = (d b : L) * v b * term (drop b d) u := by
  induction n : length d using Nat.strong_induction_on generalizing d with
  | h n ih =>
    have step (i : J) (hi : 0 < d i) :=
      ih (length (drop i d)) (by rw [← n]; exact drop_length hi |>.le) (drop i d)
        (fun j hj => h j (by simp only [drop] at hj; split at hj <;> omega)) rfl
    by_cases hb : 0 < d b
    · rw [remove hb (line a u v),multiply _ _ _ _ b b le_rfl,step b hb,
        term_zero_coeff,ite_eq_left rfl]
      have add : (d b : L) = (drop b d b : L) + 1 := by
        rw [← Nat.cast_add_one]
        exact congrArg (Nat.cast : ℕ → L) (show d b = drop b d b + 1 by
          simp [drop, Nat.sub_add_cancel hb])
      rw [add]
      by_cases hbb : 0 < drop b d b
      · have e := remove hbb u
        rw [e]
        ring
      · rw [Nat.eq_zero_of_not_pos hbb]
        simp
    · have hb' := Nat.eq_zero_of_not_pos hb
      rw [hb', Nat.cast_zero, zero_mul,zero_mul]
      by_cases hx : ∃ i, 0 < d i
      · obtain ⟨i,hi⟩ := hx
        have ne : i ≠ b := by rintro rfl; contradiction
        rw [remove hi (line a u v),multiply _ _ _ _ i b (h i hi),step i hi]
        simp [ne, drop,Ne.symm ne,hb']
      · have hd (i : J) : d i = 0 := Nat.eq_zero_of_not_pos fun he => hx ⟨i,he⟩
        simp [term,hd,coeff_one,(a.pos b).ne']

end TensorFrontier.Moments
