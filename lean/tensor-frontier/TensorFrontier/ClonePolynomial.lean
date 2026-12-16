import TensorFrontier.CloneFibers
import TensorFrontier.FallingSamples
import Mathlib.Data.Fintype.Option

/-!
# The lowest coefficient counts occupied labels with a common sign

For a multiplicity n>0 the falling factorial starts at degree one,
with coefficient (-1)^(n-1) (n-1)!. Requiring at least k occupied
labels and extracting degree k therefore forces exactly k.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open Polynomial

variable {A T F : Type} [Fintype A] [Fintype T] [Field F]

def used (f : A → Option T) := univ.filter fun t => 0 < tally f (some t)
def active (f : A → Option T) := ∑ t, tally f (some t)
def ways (f : A → Option T) := ∏ t, (tally f (some t) - 1).factorial

theorem used_iff (f : A → Option T) (t : T) :
    t ∈ used f ↔ ∃ i, f i = some t := by simp [used,tally_pos]

theorem active_sum (f : A → Option T) : tally f none + active f = Fintype.card A := by
  have h := tally_total f
  rw [Fintype.sum_option] at h
  exact h

theorem ways_pos (f : A → Option T) : 0 < ways f :=
  prod_pos fun _ _ => Nat.factorial_pos _

def pool (F : Type) [Field F] (f : A → Option T) : F[X] :=
  ∏ t, descPochhammer F (tally f (some t))

theorem pool_degree (F : Type) [Field F] (f : A → Option T) :
    (pool F f).natDegree ≤ active f := by
  unfold pool active
  refine le_trans (natDegree_prod_le _ _) ?_
  simp

theorem pool_eval (F : Type) [Field F] (f : A → Option T) (m : ℕ) :
    (pool F f).eval (m:F) = ∏ t, ((m.descFactorial (tally f (some t))) : F) := by
  simp [pool,eval_prod,descPochhammer_eval_eq_descFactorial]

def residual (F : Type) [Field F] : ℕ → F[X]
  | 0 => 1
  | n+1 => (descPochhammer F n).comp (X-1)

theorem falling_split (F : Type) [Field F] (n : ℕ) :
    descPochhammer F n = X^(if 0 < n then 1 else 0) * residual F n := by
  cases n <;> simp [residual,descPochhammer_succ_left]

theorem falling_at_neg (F : Type) [Field F] (n : ℕ) :
    (descPochhammer F n).eval (-1) = (-1:F)^n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right,eval_mul,ih,eval_sub,eval_X,eval_natCast,
      Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem residual_constant (F : Type) [Field F] (n : ℕ) :
    (residual F n).eval 0 = (-1:F)^(n-1) * (n-1).factorial := by
  cases n
  · simp [residual]
  · simp [residual,eval_comp,falling_at_neg]

theorem used_power (f : A → Option T) :
    (∑ t, if 0 < tally f (some t) then 1 else 0 : ℕ) = (used f).card := by
  simp [used]

theorem power_sum (f : A → Option T) :
    (∑ t, (tally f (some t)-1)) = active f - (used f).card := by
  have h : (∑ t, (tally f (some t)-1)) + (used f).card = active f := by
    rw [← used_power,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> omega
  omega

theorem pool_split (F : Type) [Field F] (f : A → Option T) :
    pool F f = X^(used f).card * ∏ t, residual F (tally f (some t)) := by
  simp_rw [pool,falling_split]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,used_power]

theorem pool_leading (f : A → Option T) {k : ℕ} (h : k ≤ (used f).card) :
    (pool F f).coeff k =
      if (used f).card = k then (-1:F)^(active f - k) * ways f else 0 := by
  rw [pool_split,coeff_X_pow_mul']
  rcases h.eq_or_lt with rfl|q
  · simp only [le_refl,↓reduceIte,tsub_self,coeff_zero_eq_eval_zero,eval_prod,
      residual_constant,prod_mul_distrib,prod_pow_eq_pow_sum,power_sum,ways,Nat.cast_prod]
  · simp [q.not_ge,Ne.symm q.ne]

end TensorFrontier.Hom.Inj
