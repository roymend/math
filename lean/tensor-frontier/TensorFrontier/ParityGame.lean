import TensorFrontier.ParityRows
import TensorFrontier.CountingMoves

/-!
# Counting logic cannot detect the parity discrepancy

An environment with d names sees at most d colors. If at least two
colors remain free, the row adjustments can be chosen before choosing
the new point. This supplies a bijection for the counting quantifier.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Parity

open Counting Function
variable {d k n m : ℕ}

structure Palette (k n : ℕ) where
  shade : Fin n → Fin k
  send : Matrix k → Equiv.Perm (Fin n)
  depends : ∀ D E : Matrix k, ∀ x, D (shade x) = E (shade x) → send D x = send E x

variable (o : Fin k) (L : Palette k n) (R : Palette k m)

def tint : Option (Point n m) → Fin k
  | none => o
  | some (.inl a) => L.shade a
  | some (.inr b) => R.shade b

def seen (e : Env d n m) := univ.image fun i => tint o L R (e i)

theorem visible (e : Env d n m) (i : Fin d) : tint o L R (e i) ∈ seen o L R e :=
  mem_image_of_mem (fun j => tint o L R (e j)) (mem_univ i)

theorem same_move (D E : Matrix k) (x : Option (Point n m))
    (h : D (tint o L R x) = E (tint o L R x)) :
    transport (L.send D) (R.send D) x = transport (L.send E) (R.send E) x := by
  rcases x with _|⟨a|b⟩
  · rfl
  · exact congrArg (fun t => some (Sum.inl t)) (L.depends D E a h)
  · exact congrArg (fun t => some (Sum.inr t)) (R.depends D E b h)

theorem new_set (e : Env d n m) (i : Fin d) (x : Option (Point n m))
    (D : Matrix k) (h : ∀ a ∈ seen o L R e, ∀ b, D a b = D b a) :
    Agrees (seen o L R (update e i x)) D := by
  have sub (a) (ha : a ∈ seen o L R (update e i x)) :
      a ∈ seen o L R e ∨ a = tint o L R x := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    by_cases p : j = i
    · exact Or.inr (by simp [p])
    · exact Or.inl (by rw [update_of_ne p];exact visible o L R e j)
  intro a ha b hb
  rcases sub _ ha with u|rfl
  · exact h _ u _
  rcases sub _ hb with v|rfl
  · exact (h _ v _).symm
  rfl

variable (c : Row k)

def relation (e f : Env d n m) : Prop :=
  ∃ D : Matrix k, Correct c D ∧ Agrees (seen o L R e) D ∧
    ∀ i, f i = transport (L.send D) (R.send D) (e i)

include o in
theorem parity_game (room : d+1 < k) (X Y : Counting.Table n m)
    (h : ∀ D : Matrix k, Correct c D → ∀ a b, D (L.shade a) (R.shade b) =
      D (R.shade b) (L.shade a) → X a b = Y (L.send D a) (R.send D b)) :
    Indist d X Y := by
  have step : BijectiveGame X Y (relation (d := d) o L R c) := by
    rintro e f ⟨D,hD,sym,tr⟩
    have size : (seen o L R e).card ≤ d := by
      simpa [seen] using (card_image_le (s := univ) (f := fun i => tint o L R (e i)))
    obtain ⟨E,hE,eq,all⟩ := adjust _ (by omega : (seen o L R e).card + 1 < k)
      c D (fun i _ => hD i) sym
    have mt (i) : f i = transport (L.send E) (R.send E) (e i) :=
      (tr i).trans (same_move o L R D E _ (eq _ (visible o L R e i)).symm)
    have next_move (i : Fin d) (x : Option (Point n m)) :
        relation o L R c (update e i x)
          (update f i (transport (L.send E) (R.send E) x)) := by
      refine ⟨E,hE,new_set o L R e i x E all,fun j => ?_⟩
      by_cases p : j = i
      · simp [p]
      · rw [update_of_ne p,update_of_ne p,mt]
    refine ⟨L.send E,R.send E,mt,?_,fun i a => next_move i (some (.inl a)),
      fun i b => next_move i (some (.inr b))⟩
    intro i j a b hi _
    have mem := visible o L R e i
    rw [hi] at mem
    exact h E hE a b (all _ mem _)
  apply step.indist
  obtain ⟨D,hD,_⟩ := adjust ∅ (by simp;omega : (∅ : Finset (Fin k)).card + 1 < k)
    c 0 (by simp) (by simp [Agrees])
  refine ⟨D,hD,?_,fun _ => rfl⟩
  intro a ha b hb
  obtain ⟨_,_,rfl⟩ := mem_image.mp ha
  obtain ⟨_,_,rfl⟩ := mem_image.mp hb
  rfl

end TensorFrontier.Hom.Inj.Parity
