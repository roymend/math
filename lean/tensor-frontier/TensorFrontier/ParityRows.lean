import TensorFrontier.MatchingWitness
import Mathlib.Data.ZMod.Basic

/-!
# A parity test on a complete graph

A row gives one bit for every other color. The bit at the row's
own color is unused. Symmetry forces the total parity to vanish,
but any partially symmetric collection of rows can be readjusted
outside the visible colors to hide a prescribed parity discrepancy.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Parity

abbrev Bit := ZMod 2
abbrev Row (k : ℕ) := Fin k → Bit
abbrev Matrix (k : ℕ) := Fin k → Row k
variable {k : ℕ}

theorem twice (a : Bit) : a + a = 0 := by
  rw [← two_mul,show (2 : Bit) = 0 by decide,zero_mul]

def parity (i : Fin k) (x : Row k) := ∑ j : Fin k, if i = j then 0 else x j

theorem add_parity (i : Fin k) (x y : Row k) :
    parity i (x+y) = parity i x + parity i y := by
  unfold parity
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.add_apply];split <;> simp

def unitBit (o : Fin k) (z : Bit) : Row k := fun i => if i = o then z else 0

theorem unit_parity {i j : Fin k} (h : i ≠ j) (z : Bit) : parity i (unitBit j z) = z := by
  unfold parity unitBit
  rw [sum_eq_single j]
  · simp [h]
  · intro a _ e
    simp [e]
  · simp

def Correct (c : Row k) (D : Matrix k) := ∀ i, parity i (D i) = c i
def Agrees (S : Finset (Fin k)) (D : Matrix k) :=
  ∀ i ∈ S, ∀ j ∈ S, D i j = D j i

theorem symmetric_sum (D : Matrix k) (h : ∀ i j, D i j = D j i) :
    ∑ i : Fin k, parity i (D i) = 0 := by
  let g (i j : Fin k) := if i < j then D i j else 0
  have e (i j : Fin k) : (if i = j then 0 else D i j) = g i j + g j i := by
    rcases lt_trichotomy i j with t|t|t
    · simp [g,t,t.ne,t.not_gt]
    · subst j; simp [g]
    · simp [g,t,t.ne',t.not_gt,h i j]
  simp only [parity,e,sum_add_distrib]
  rw [sum_comm (f := fun i j => g j i)]
  exact twice _

/-- Leave the visible rows unchanged. Each unseen row can satisfy
the required parity by using another unseen column. -/
theorem adjust (S : Finset (Fin k)) (room : S.card + 1 < k) (c : Row k) (D : Matrix k)
    (live : ∀ i ∈ S, parity i (D i) = c i) (ok : Agrees S D) :
    ∃ E : Matrix k, Correct c E ∧ (∀ i ∈ S, E i = D i) ∧
      ∀ i ∈ S, ∀ j, E i j = E j i := by
  have row (i : Fin k) : ∃ v : Row k, parity i v = c i ∧
      (i ∈ S → v = D i) ∧ ∀ j ∈ S, v j = D j i := by
    by_cases p : i ∈ S
    · exact ⟨D i,live i p,fun _ => rfl,ok i p⟩
    have lt : (insert i S).card < (univ : Finset (Fin k)).card := by
      simpa [card_insert_of_notMem p] using room
    obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card lt
    simp only [mem_insert,not_or] at hr
    let w := fun j => D j i
    refine ⟨w + unitBit r (c i - parity i w),?_,fun h => (p h).elim,?_⟩
    · rw [add_parity,unit_parity (Ne.symm hr.1),add_sub_cancel]
    · intro j hj
      have ne : j ≠ r := fun q => hr.2 (q ▸ hj)
      simp [w,unitBit,ne]
  choose E a b d using row
  exact ⟨E,a,b,fun i hi j => by rw [b i hi,d j i hi]⟩

end TensorFrontier.Hom.Inj.Parity
