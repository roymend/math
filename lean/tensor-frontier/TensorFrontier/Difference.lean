import TensorFrontier.MomentSum

/-!
# Finite differences in one-row directions

A term involving fewer than k rows is killed by k successive differences.
The low part need not have a sparse expansion.
-/
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {J L : Type} [Field L]

def row (a : Orders J) (t : L) : J → L := fun j => t ^ a j

def D (a : Orders J) : ℕ → ((J → L) → L) → (J → L) → Prop
  | 0, f, u => f u = 0
  | n+1, f, u => ∀ t : L, D a n (fun v => f (v + row a t) - f v) u

variable {a : Orders J} {n : ℕ} {f g : (J → L) → L} {u : J → L}

theorem D.add (hf : D a n f u) (hg : D a n g u) :
    D a n (fun v => f v + g v) u := by
  induction n generalizing f g with
  | zero => exact show f u + g u = 0 from by rw [show f u = 0 from hf,show g u = 0 from hg,add_zero]
  | succ n ih =>
    simp only [D] at hf hg ⊢
    intro t
    convert ih (hf t) (hg t) using 2
    ring

theorem D.scale (hf : D a n f u) (c : L) :
    D a n (fun v => c * f v) u := by
  induction n generalizing f with
  | zero => exact show c * f u = 0 from by rw [show f u = 0 from hf,mul_zero]
  | succ n ih =>
    simp only [D] at hf ⊢
    simp_rw [← mul_sub]
    exact fun t => ih (hf t)

theorem D.zero (a : Orders J) (n : ℕ) (u : J → L) : D a n (fun _ => (0:L)) u := by
  induction n <;> simp_all [D]

theorem D.sum {I : Type} {s : Finset I} {f : I → (J → L) → L}
    (h : ∀ i ∈ s, D a n (f i) u) : D a n (fun v => ∑ i ∈ s, f i v) u := by
  induction s using Finset.induction_on with
  | empty => simpa using D.zero a n u
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem D.shift (w : J → L) (hf : D a n f (u+w)) :
    D a n (fun v => f (v+w)) u := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    simp only [D] at hf ⊢
    intro t
    simp_rw [add_right_comm _ (row a t) w]
    exact ih (hf t)

theorem D.multiply (hf : ∀ u, D a n f u) (j : J) (u : J → L) :
    D a (n+1) (fun v => v j * f v) u := by
  induction n generalizing f with
  | zero =>
    simp only [D] at hf ⊢
    simp [hf]
  | succ n ih =>
    rw [D]
    intro t
    have h : ∀ x, D a n (fun v => f (v + row a t) - f v) x :=
      fun x => by have hx := hf x; rw [D] at hx; exact hx t
    have k := (ih h).add ((D.shift (row a t) (hf (u+row a t))).scale (row a t j))
    convert k using 2
    simp only [Pi.add_apply]
    ring

theorem D.term_low [Fintype J] (a : Orders J) (d : J → ℕ) (h : length d < n)
    (u : J → L) : D a n (term d) u := by
  induction n generalizing d u with
  | zero => omega
  | succ n ih =>
    by_cases ex : ∃ j, 0 < d j
    · obtain ⟨j,hj⟩ := ex
      have hl := drop_length hj
      have eq : (term d : (J → L) → L) = fun v => v j * term (drop j d) v := funext (remove hj)
      rw [eq]
      exact D.multiply (ih _ (by omega)) _ _
    · have hd (j) : d j = 0 := Nat.eq_zero_of_not_pos fun e => ex ⟨j,e⟩
      rw [D]
      intro t
      simpa [term,hd] using D.zero a n u

theorem D.coefficient [Infinite L] (P : (J → L) → Polynomial L)
    (h : ∀ t, D a n (fun v => (P v).eval t) u) (k : ℕ) :
    D a n (fun v => (P v).coeff k) u := by
  induction n generalizing P with
  | zero =>
    have hz : P u = 0 := Polynomial.funext fun t => (show (P u).eval t = 0 from h t).trans
      (eval_zero.symm)
    simp [D,hz]
  | succ n ih =>
    rw [D]
    intro s
    have hh (t : L) : D a n (fun v => (P (v+row a s) - P v).eval t) u := by
      simp only [eval_sub]
      have := h t
      rw [D] at this
      exact this s
    simpa only [coeff_sub] using ih (fun v => P (v+row a s) - P v) hh

end TensorFrontier.Moments
