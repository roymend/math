import PrimeBounds.Network
/-!
# Killing the first derivatives in successive intervals

Choose a kernel lift for each elementary matrix independently.
The generic frame is the same for all of these choices.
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

variable (u : Strip N L d) (σ : J ≃ Fin d)
variable (w : List (Operand (FieldOf K N) N)) (cap : ℕ)

def entry (i : J) (j : Fin cap) : FieldOf K N :=
  (w.getD (cap * (σ i).val + j.val) (0,0)).1

def gradients (i : J) (j : Fin cap) (a b : N) :=
  partialD (.inl (a,b)) (entry σ w cap i j)

def moves (H : J → L → L → Block K N) (i : J) (a b : L) := perturb (H i a b)

def selection (H : J → L → L → Block K N) (r : Row J L) (i : J) :=
  H i (r (some i,false)) (r (some i,true))

omit [LinearOrder J] in
theorem lifts (h : cap < u.top.card * u.bot.card) :
    ∃ H : J → L → L → Block K N,
      (∀ r, Chain u σ r (selection H r)) ∧
      ∀ i a b, Good (gradients σ w cap i) (mat K N) (H i a b) := by
  have e (i : J) (a b : L) := compress (gradients σ w cap i) (mat K N)
    u.top u.bot (by simpa using h)
    (u.atBlock (σ i).castSucc a) (u.atBlock (σ i).succ b) (u.nb _ _)
  choose H hh he using e
  exact ⟨H,fun r i => he i _ _,hh⟩

omit [LinearOrder J] [Fintype N] [DecidableEq N] in
theorem entry_eq (hc : 0 < cap) (p a v l) (e : w = p ++ (a,v) :: l)
    (i : J) (hi : (σ i).val = p.length / cap) :
    entry σ w cap i ⟨p.length % cap,Nat.mod_lt _ hc⟩ = a := by
  rw [entry,hi,Nat.div_add_mod,e,List.getD_eq_getElem?_getD,
    List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem choose_moves (hc : 0 < cap) (h : cap < u.top.card * u.bot.card) :
    ∃ H : J → L → L → Block K N, (∀ r, Chain u σ r (selection H r)) ∧
      Silenced (up K N) (moves H) w σ cap := by
  obtain ⟨H,hh,he⟩ := lifts u σ w cap h
  refine ⟨H,hh,?_⟩
  intro p a v l ep i hi
  let t : Fin cap := ⟨p.length % cap,Nat.mod_lt _ hc⟩
  funext r
  have eg := he i (r (some i,false)) (r (some i,true)) t
  rw [← entry_eq σ w cap hc p a v l ep i hi]
  simp only [marked,jet_single,Fintype.sum_sum_type,Fintype.sum_prod_type,along,moves,
    perturb,zero_mul,Finset.sum_const_zero,add_zero]
  exact eg

end Solve
end Circuit
end PrimeBounds
