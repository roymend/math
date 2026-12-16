import TensorFrontier.WordMachine
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod

/-!
# Fuel, finite control and the size of a two-stack computation

The fuel supplied to a halting machine can be increased without
changing its output. A step can push or emit at most a fixed
number of symbols, since the entire transition table is finite.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Machine

variable {A B : Type} (M : Machine A B)

theorem fuel {t : ℕ} {q : M.State} {l r : List M.Cell} {y : List B}
    (h : M.run t q l r = some y) {s : ℕ} (le : t ≤ s) : M.run s q l r = some y := by
  induction t generalizing q l r s y with
  | zero => simp [run] at h
  | succ t ih =>
    cases s with
    | zero => omega
    | succ s =>
      simp only [run] at h ⊢
      revert h
      cases h : M.transition q l.head? r.head? with
      | none => exact id
      | some a =>
        obtain ⟨p,u,v,w⟩ := a
        dsimp only
        cases e : M.run t p (u ++ l.tail) (v ++ r.tail) with
        | none => simp
        | some a => rw [ih e (Nat.le_of_succ_le_succ le)]; exact id

abbrev Key := M.State × Option M.Cell × Option M.Cell

def size (σ : M.Key) : ℕ :=
  match M.transition σ.1 σ.2.1 σ.2.2 with
  | none => 0
  | some (_,u,v,w) => u.length + v.length + w.length

def cap : ℕ := ∑ i, M.size i

theorem push_le {q p : M.State} {l r : Option M.Cell} {u v : List M.Cell} {w : List B}
    (h : M.transition q l r = some (p,u,v,w)) :
    u.length + v.length + w.length ≤ M.cap := by
  have e : M.size (q,l,r) ≤ M.cap :=
    single_le_sum (f := M.size) (fun _ _ => Nat.zero_le _) (mem_univ _)
  simpa [size,h] using e

theorem output_bound {t : ℕ} {q : M.State} {l r : List M.Cell} {w : List B}
    (h : M.run t q l r = some w) : w.length ≤ M.cap * t := by
  induction t generalizing q l r w with
  | zero => simp [run] at h
  | succ t ih =>
    rw [run] at h
    cases e : M.transition q l.head? r.head? with
    | none =>
      simp [e] at h
      subst w
      simp
    | some a =>
      obtain ⟨p,u,v,z⟩ := a
      simp [e] at h
      obtain ⟨y,hy,rfl⟩ := h
      rw [List.length_append, Nat.mul_succ]
      have := M.push_le e
      have := ih hy
      omega

end TensorFrontier.Cubic.Hardness.Machine
