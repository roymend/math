import TensorFrontier.Sparse
import TensorFrontier.Difference

/-!
# A sparse high part survives arbitrarily many low terms

The finite difference at each reserved row removes the constant term.
At the first affected order the remaining coefficient is an ordinary
partial derivative of the formal polynomial in moments.
-/
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {J I L : Type} [Fintype J] [Field L]
    {s : Finset I} {d : I → J → ℕ} {c : I → L} {a : Orders J}

variable {u : J → L} {k r : ℕ}

private theorem D.deriv [Infinite L] {b : J} (h : D a (k+1) (value s d c) u)
    (hb : Least a s d b) :
    D a k (value (pos s d b) (reduced d b) (diff d c b)) u := by
  let P (v : J → L) := along a s d c v (fun _ => 1) - C (value s d c v)
  have eq (v : J → L) : (P v).coeff (a b) =
      value (pos s d b) (reduced d b) (diff d c b) v := by
    unfold P
    rw [coeff_sub,leading hb,coeff_C_of_ne_zero (a.pos b).ne',
      sub_zero,one_mul]
  have e (t : L) : D a k (fun v => (P v).eval t) u := by
    simp only [P,eval_sub,along_eval,eval_C,one_mul]
    rw [D] at h
    exact h t
  simpa only [eq] using D.coefficient P e (a b)

omit [Fintype J] in
private theorem D.all_reachable (f : (J → L) → L)
    (h : ∀ v, Reach a (r+k) v → f v = 0) (hu : Reach a r u) : D a k f u := by
  induction k generalizing f with
  | zero => exact h u hu
  | succ k ih =>
    rw [D]
    intro t
    apply ih
    intro v hv
    rw [h (v + row a t) (hv.add (Reach.single a t)), h v (hv.mono (by omega)),sub_zero]

theorem survives {K : Type} [Field K] [CharZero K] [Algebra K L] [CharZero L] [IsAlgClosed L]
    (rich : Rich K L) (a : Orders J) {t : ℕ} (hs : Distinct s d c) (hc : s.card ≤ 2^t)
    (high : ∀ i ∈ s, k ≤ length (d i)) :
    ∃ u : J → L, Reach a (cost t 0) u ∧ ¬ D a k (value s d c) u := by
  induction k generalizing s d c with
  | zero =>
    obtain ⟨u,hu,_,hz⟩ := sparse rich a t ∅ hs hc (by simp)
    exact ⟨u,hu,hz⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := hs.ne
    have ex : ∃ j, 0 < d i j := by
      by_contra! no
      have hz : length (d i) = 0 :=
        sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (no j))
      have := high i hi
      omega
    obtain ⟨b,hb,ne⟩ := choose_least a ⟨i,hi,ex⟩
    have bound : (pos s d b).card ≤ 2^t := (card_filter_le _ _).trans hc
    have degree (l) (hl : l ∈ pos s d b) : k ≤ length (reduced d b l) := by
      obtain ⟨hl,hp⟩ := mem_filter.mp hl
      have he := drop_length hp
      have := high l hl
      unfold reduced
      omega
    obtain ⟨u,hu,hn⟩ := ih (hs.deriv ne) bound degree
    exact ⟨u,hu,fun h => hn (h.deriv hb)⟩

/-- The high part can have up to 2^t terms of arbitrary degree. All
other terms are unrestricted in number, with degree strictly below k. -/
theorem high_nonzero {K B : Type} [Field K] [CharZero K] [Algebra K L] [CharZero L]
    [IsAlgClosed L] (rich : Rich K L) (a : Orders J) {t m : ℕ}
    (hs : Distinct s d c) (hc : s.card ≤ 2^t) (high : ∀ i ∈ s, k ≤ length (d i))
    (w : Finset B) (e : B → J → ℕ) (f : B → L) (low : ∀ i ∈ w, length (e i) < k)
    (room : cost t 0 + k ≤ m) :
    ∃ x : Fin m → L, value s d c (fun j => moment x (a j)) +
      value w e f (fun j => moment x (a j)) ≠ 0 := by
  obtain ⟨u,hu,hn⟩ := survives rich a hs hc high
  by_contra! no
  have h : D a k (fun v => value s d c v + value w e f v) u := by
    apply D.all_reachable _ _ hu
    intro v hv
    obtain ⟨x,hx⟩ := (hv.mono room).fin
    have hz := no x
    change value s d c (fun j => moment x (a j)) + value w e f (fun j => moment x (a j)) = 0 at hz
    rwa [show (fun j => moment x (a j)) = v by exact funext hx] at hz
  have hl : D a k (value w e f) u := D.sum (f := fun i x => f i * term (e i) x)
    fun i hi => (D.term_low a _ (low i hi) _).scale (f i)
  apply hn
  simpa only [neg_one_mul,add_neg_cancel_right] using h.add (hl.scale (-1))

end TensorFrontier.Moments
