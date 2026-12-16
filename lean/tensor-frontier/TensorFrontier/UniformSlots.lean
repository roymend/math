import TensorFrontier.Boxes
import TensorFrontier.InputBudget

/-!
# A designated r-table for each block of consecutive vertices

Place the final short block inside the last r positions. Every other
block has exactly r positions. Also, each pair of positions belongs
to at least one r-table, even when the two positions coincide.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]

theorem pair (hr : 2 ≤ r) (hk : r ≤ k) (i j : Fin k) :
    ∃ h : Slot k r, i ∈ h.val ∧ j ∈ h.val := by
  have size : ({i,j} : Finset _).card ≤ r := (card_le_two ..).trans hr
  obtain ⟨S,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ _) size (by simpa using hk)
  exact ⟨⟨S,eq⟩,sub (by simp),sub (by simp)⟩

def blocks (k r : ℕ) := (k-1)/r+1

theorem ceil (hr : 0 < r) (hk : r ≤ k) : blocks k r = k ⌈/⌉ r := by
  rw [Nat.ceilDiv_eq_add_pred_div,show k+r-1 = k-1+r by omega,Nat.add_div_right _ hr]
  rfl

abbrev Block (k r : ℕ) := Fin (blocks k r)

instance positiveBlocks : NeZero (blocks k r) := ⟨Nat.succ_ne_zero _⟩

def blockOf (r : ℕ) (i : Fin k) : Block k r :=
  ⟨i.val/r,Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩

namespace Block

def first (u : Block k r) := min (u.val*r) (k-r)

theorem ordered (hr : 0 < r) (hk : r ≤ k) {u v : Block k r} (lt : u < v) :
    first u < first v := by
  have h := Nat.mul_le_mul_right r (show u.val+1 ≤ v.val from lt)
  rw [Nat.succ_mul] at h
  have l := (Nat.le_div_iff_mul_le hr).mp (show v.val ≤ (k-1)/r from Nat.le_of_lt_succ v.isLt)
  unfold first
  omega

def position (hk : r ≤ k) (u : Block k r) : Fin r ↪ Fin k where
  toFun j := ⟨first u+j.val,by have := min_le_right (u.val*r) (k-r);unfold first;omega⟩
  inj' := by intro i j e;exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

def table (hk : r ≤ k) (u : Block k r) : Slot k r :=
  ⟨univ.map (position hk u),by simp⟩

theorem includes (hk : r ≤ k) (u : Block k r) (i : Fin k) :
    i ∈ (table hk u).val ↔ first u ≤ i.val ∧ i.val < first u+r := by
  rw [table,mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    change first u ≤ first u+j.val ∧ first u+j.val < first u+r
    omega
  · rintro ⟨a,b⟩
    exact ⟨⟨i.val-first u,by omega⟩,mem_univ _,Fin.ext (Nat.add_sub_of_le a)⟩

theorem assigned (hr : 0 < r) (hk : r ≤ k) (i : Fin k) : i ∈ (table hk (blockOf r i)).val := by
  rw [includes]
  have lo := Nat.div_mul_le_self i.val r
  have hi := Nat.lt_div_mul_add (a := i.val) hr
  simp only [first,blockOf]
  omega

theorem different (hr : 0 < r) (hk : r ≤ k) {u v : Block k r} (lt : u < v) :
    table hk u ≠ table hk v := by
  let i := position hk u ⟨0,hr⟩
  have mem : i ∈ (table hk u).val := mem_map.mpr ⟨_,mem_univ _,rfl⟩
  intro e
  rw [e,includes] at mem
  exact (ordered hr hk lt).not_ge mem.1

def designated (hr : 0 < r) (hk : r ≤ k) : Block k r ↪ Slot k r where
  toFun := table hk
  inj' := by
    intro u v eq
    rcases lt_trichotomy u v with low|same|high
    · exact (different hr hk low eq).elim
    · exact same
    · exact (different hr hk high eq.symm).elim

end Block


end TensorFrontier.Robust
