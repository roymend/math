import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An exact checker for sparse linear identities

Evaluate the expression at formal variables xₖ = B^k. If the sum of the
absolute coefficients (including all repeated terms) is less than B, a
zero evaluation is an identity. This is deterministic, with no modular
probability of error. Integer arithmetic is reduced by the Lean kernel.
-/
namespace TensorFrontier.Digits

abbrev Poly := List (ℤ × ℕ)

def weight : Poly → ℕ
  | [] => 0
  | (c,_) :: p => c.natAbs + weight p

def pack (B : ℕ) : Poly → ℤ
  | [] => 0
  | (c,i) :: p => c * ((B^i : ℕ) : ℤ) + pack B p

noncomputable def eval (x : ℕ → ℝ) : Poly → ℝ
  | [] => 0
  | (c,i) :: p => c*x i + eval x p

private def low : Poly → ℤ
  | [] => 0
  | (c,0) :: p => c + low p
  | (_,_+1) :: p => low p

private def pop : Poly → Poly
  | [] => []
  | (_,0) :: p => pop p
  | (c,i+1) :: p => (c,i) :: pop p

private theorem expand (B : ℕ) (p : Poly) : pack B p = low p + B*pack B (pop p) := by
  induction p with
  | nil => simp [pack,low,pop]
  | cons a p ih =>
    obtain ⟨c,i⟩ := a
    cases i <;> simp only [pack,low,pop,ih,pow_zero,pow_succ,Nat.cast_mul,Nat.cast_one] <;> ring

private theorem separate (x : ℕ → ℝ) (p : Poly) :
    eval x p = low p*x 0 + eval (fun i => x (i+1)) (pop p) := by
  induction p with
  | nil => simp [eval,low,pop]
  | cons a p ih =>
    obtain ⟨c,i⟩ := a
    cases i <;> simp only [eval,low,pop,ih,Int.cast_add] <;> ring

private theorem controls (p : Poly) :
    (low p).natAbs ≤ weight p ∧ weight (pop p) ≤ weight p := by
  induction p with
  | nil => simp [weight,low,pop]
  | cons a p ih =>
    obtain ⟨c,i⟩ := a
    have h := Int.natAbs_add_le c (low p)
    cases i <;> simp only [weight,low,pop] <;> omega

private theorem smaller (p : Poly) (n : ℕ) (h : ∀ a ∈ p, a.2 < n+1) :
    ∀ a ∈ pop p, a.2 < n := by
  induction p with
  | nil => simp [pop]
  | cons a p ih =>
    obtain ⟨c,i⟩ := a
    have h0 : i < n+1 := h (c,i) (by simp)
    have hh := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    cases i with
    | zero => exact hh
    | succ i =>
      rw [pop]
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact Nat.lt_of_succ_lt_succ h0
      exact hh _ ha

private theorem sound_aux (n : ℕ) {B : ℕ} {p : Poly} (h : ∀ a ∈ p, a.2 < n)
    (hw : weight p < B) (he : pack B p = 0) (x : ℕ → ℝ) : eval x p = 0 := by
  induction n generalizing p x with
  | zero =>
    cases p with
    | nil => rfl
    | cons a p => exact absurd (h a (by simp)) (Nat.not_lt_zero _)
  | succ n ih =>
    have hb : (B:ℤ) ≠ 0 := by omega
    rw [expand] at he
    have hd : (B:ℤ) ∣ low p := ⟨-pack B (pop p),by linarith only [he]⟩
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ((controls p).1.trans_lt hw)
    rw [h0,zero_add] at he
    rw [separate,h0,Int.cast_zero,zero_mul,zero_add]
    exact ih (smaller p n h) ((controls p).2.trans_lt hw) ((mul_eq_zero.mp he).resolve_left hb) _

theorem sound {B : ℕ} {p : Poly} (hw : weight p < B) (he : pack B p = 0)
    (x : ℕ → ℝ) : eval x p = 0 := by
  have h : ∃ n, ∀ a ∈ p, a.2 < n := by
    clear hw he
    induction p with
    | nil => exact ⟨0, by simp⟩
    | cons a p ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨max (a.2+1) n,fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl|hb
      · omega
      exact (hn _ hb).trans_le (le_max_right _ _)
  obtain ⟨n,hn⟩ := h
  exact sound_aux n hn hw he x

theorem eval_append (x : ℕ → ℝ) (p q : Poly) : eval x (p ++ q) = eval x p + eval x q := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    obtain ⟨c,i⟩ := a
    simp only [List.cons_append,eval,ih,add_assoc]

end TensorFrontier.Digits
