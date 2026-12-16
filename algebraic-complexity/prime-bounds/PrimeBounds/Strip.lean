import PrimeBounds.Inverse
import PrimeBounds.Word
/-!
# The visible blocks in the mixed inverse recurrence
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [Fintype N] [DecidableEq N]

open Solve.Flag
variable {J : Type} [LinearOrder J]
variable {L : Type} {d : ℕ}

structure Strip (N L : Type) (d : ℕ) where
  top : Finset N
  bot : Finset N
  sep : Disjoint top bot
  atBlock : Fin (d+1) → L → N
  inj : ∀ {a b i j}, atBlock a i = atBlock b j → a = b ∧ i = j
  nt : ∀ a i, atBlock a i ∉ top
  nb : ∀ a i, atBlock a i ∉ bot

variable (u : Strip N L d) (σ : J ≃ Fin d) (r : Row J L)

def first (u : Strip N L d) (r : Row J L) := u.atBlock 0 (r (initial J))
def last (u : Strip N L d) (r : Row J L) := u.atBlock (Fin.last d) (r (terminal J))
def headAt (i : J) := u.atBlock (σ i).castSucc (r (some i,false))
def tailAt (i : J) := u.atBlock (σ i).succ (r (some i,true))

def Chain (A : J → Block K N) : Prop :=
  ∀ i, ∀ a ∉ u.top, ∀ b ∉ u.bot, A i a b = if a = headAt u σ r i ∧ b = tailAt u σ r i then 1 else 0

variable {u σ r} {A : J → Block K N} {x : N → FieldOf K N}

omit [LinearOrder J] in
theorem Chain.apply {D : Block K N} (h : Chain u σ r A)
    (hd : ∀ b ∈ u.bot, D b (last u r) = 0) (a : N) (ha : a ∉ u.top) (i : J) :
    (A i * D) a (last u r) =
      if a = headAt u σ r i then D (tailAt u σ r i) (last u r) else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (tailAt u σ r i) (Finset.mem_univ _)]
  · rw [h _ _ ha (tailAt u σ r i) (u.nb _ _)]
    simp [ite_mul]
  · intro b _ hb
    by_cases hb' : b ∈ u.bot
    · rw [hd _ hb',mul_zero]
    · rw [h _ _ ha _ hb']
      simp [hb]

theorem Chain.bottom (h : Chain u σ r A) (hx : Solves x) (s : Finset J) :
    ∀ a ∈ u.bot, core A x s a (last u r) = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a ha
    have hn : a ∉ u.top := fun m => Finset.disjoint_left.mp u.sep m ha
    rcases s.eq_empty_or_nonempty with rfl|hs
    · have ne : a ≠ last u r := fun e => u.nb _ _ (e ▸ ha)
      rw [core_empty A hx,Matrix.one_apply,ite_eq_right ne]
    rw [core_step A hx hs,Matrix.neg_apply,Matrix.sum_apply]
    refine neg_eq_zero.mpr (Finset.sum_eq_zero fun i hi => ?_)
    have ne : a ≠ headAt u σ r i := fun e => u.nb _ _ (e ▸ ha)
    rw [h.apply (ih _ (Finset.erase_ssubset hi)) a hn,ite_eq_right ne]

theorem Chain.step (h : Chain u σ r A) (hx : Solves x) {s : Finset J} (hs : s.Nonempty)
    (a : N) (ha : a ∉ u.top) :
    core A x s a (last u r) = -(∑ i ∈ s, if a = headAt u σ r i
      then core A x (s.erase i) (tailAt u σ r i) (last u r) else 0) := by
  rw [core_step A hx hs,Matrix.neg_apply,Matrix.sum_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => h.apply (h.bottom hx _) a ha i)

end Solve
end Circuit
end PrimeBounds
