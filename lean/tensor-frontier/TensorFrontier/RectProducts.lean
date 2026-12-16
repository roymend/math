import TensorFrontier.RectWeights
import TensorFrontier.DeletionSum

/-! # The central product and the two placement weights -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open MvPolynomial
variable {X Y F I A B : Type} [Field F] {s t d : ℕ}

open Inj.Cover Inj.Saturated
namespace Wired
variable {J : Type} {N k : ℕ}
  {l : Rearrange X Y → Equiv.Perm I} {r : Rearrange X Y → Equiv.Perm J}
  {Z : I → J → Poly F X Y} {U : Finset I} {V : Finset J}

def branches (l : Rearrange X Y → Equiv.Perm I) (r : Rearrange X Y → Equiv.Perm J)
    (U : Finset I) (V : Finset J) :=
  pair (pair (trivialMotion X Y Unit) (fun p => embeddings ↥U (l p)))
    (fun p => embeddings ↥V (r p))

theorem center (h : Wired l r Z) (M : I → J → Bool) (u : U.card ≤ N) (v : V.card ≤ N) :
    Built (branches l r U V) (bundle N (bundle N 6))
      (fun a => middle M Z U V a.1.2 a.2) := by
  let ρ := still (still (branches l r U V) ↥U) ↥V
  have t := h.entry (ρ := ρ) (fun a => a.1.1.1.2 a.1.2)
    (fun a => a.1.1.2 a.2) (fun _ _ => rfl) (fun _ _ => rfl)
  have c := t.retain (fun a => M a.1.2.val a.2.val) (fun _ _ => Iff.rfl)
  exact (c.prod (by simpa using v : Fintype.card ↥V ≤ N)).prod (by simpa using u)

theorem right_weight (h : Wired l r Z) (V : Finset J) (u : U.card ≤ N) :
    Built (still (pair (branches l r U V) r) (Finset ↥U)) (weight N)
      (fun a => weights (flip Z) a.1.1.2 a.1.1.1.2 a.1.2 a.2) :=
  h.exchange.weighted (ρ := still (pair (branches l r U V) r) (Finset ↥U))
    (by simpa using u : Fintype.card ↥U ≤ N)
    (fun a => a.1.1.2) (fun a => a.1.1.1.2) (fun a => a.1.2) (fun a => a.2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def leftMotion (l : Rearrange X Y → Equiv.Perm I) (r : Rearrange X Y → Equiv.Perm J)
    (U : Finset I) (V : Finset J) :=
  still (pair (branches l r U V) l) (Finset ↥V × Bool)

variable [Fintype J]

theorem whole (h : Wired l r Z) (U : Finset I) (V : Finset J)
    (n : Fintype.card J ≤ N) :
    Built (leftMotion l r U V) (bundle N 6)
      (fun a => fullRow Z V a.1.1.2 a.1.2 a.2.2) := by
  let σ := pair (leftMotion l r U V) r
  have t := h.entry (ρ := σ) (fun a => a.1.1.2) Prod.snd
    (fun _ _ => rfl) (fun _ _ => rfl)
  have e := t.retain (fun a => a.2 ∉ Set.range a.1.1.1.2 ∧ a.1.2.2)
    (fun p a => and_congr (not_congr (moved (r p) _ _)) Iff.rfl)
  apply (e.prod n).rewrite
  intro a
  unfold fullRow
  refine prod_congr rfl fun j _ => ?_
  by_cases w : j ∈ Set.range a.1.1.2 <;> simp [w]

theorem left_weight (h : Wired l r Z) (U : Finset I) (V : Finset J)
    (n : Fintype.card J ≤ N) :
    Built (leftMotion l r U V) (times (weight N) (bundle N 6))
      (fun a => dense Z U V a.1.1.1.2 a.1.1.2 a.1.2 a.2) := by
  have v := (card_le_univ V).trans n
  have w := h.weighted (ρ := leftMotion l r U V)
    (by simpa using v : Fintype.card ↥V ≤ N)
    (fun a => a.1.1.1.2) (fun a => a.1.1.2) (fun a => a.1.2) (fun a => a.2.1)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  exact w.mul (h.whole U V n)

end Wired

end TensorFrontier.Hom.Rectangular
