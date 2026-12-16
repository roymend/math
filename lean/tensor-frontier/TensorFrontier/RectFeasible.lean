import TensorFrontier.RectAssembly
import TensorFrontier.DeletionLogic

/-!
# Polynomial-size rigid symmetric circuits for near-full patterns

Pinning a bounded number of positions is sufficient. The more
general criterion permits many pins if the assignment counts
remain polynomial and the type counts remain bounded.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open Inj.Cover Inj.Saturated MvPolynomial
variable {I X Y F : Type} [Fintype X] [Fintype Y] [Field F] {k b : ℕ}
  {M : X → Y → Bool}

def Feasible (M : X → Y → Bool) (k b : ℕ) :=
  ∃ U V, (RowOnly M U V ∧ Wired.Counts M U V k b) ∨
    (RowOnly (Function.swap M) V U ∧ Wired.Counts (Function.swap M) V U k b)

theorem injections (U : Finset X) :
    Fintype.card (↥U ↪ X) ≤ (Fintype.card X)^U.card := by
  have le := Fintype.card_le_of_injective (fun e : ↥U ↪ X => (e : ↥U → X))
    (fun _ _ p => Function.Embedding.ext (congrFun p))
  rwa [Fintype.card_fun,Fintype.card_coe] at le

theorem few_pins {U : Finset X} {V : Finset Y} {N : ℕ}
    (u : U.card ≤ k) (v : V.card ≤ k)
    (a : Fintype.card X ≤ N) (b : Fintype.card Y ≤ N) :
    Wired.Counts M U V (2^k*2) ((N+1)^k) := by
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) u
  have r := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide : 0 < 2) v)
  refine ⟨(card_le_univ _).trans ?_,(card_le_univ _).trans ?_,?_,?_⟩
  · simpa using r
  · simpa using l.trans (show 2^k ≤ 2^k*2 by omega)
  · exact (injections U).trans ((Nat.pow_le_pow_left (a.trans (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) u))
  exact (injections V).trans ((Nat.pow_le_pow_left (b.trans (Nat.le_succ _)) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) v))

theorem feasible (h : Thin M k) :
    Feasible M (2^k*2) ((Fintype.card X + Fintype.card Y + 1)^k) := by
  have a : Fintype.card X ≤ Fintype.card X + Fintype.card Y := Nat.le_add_right ..
  have b : Fintype.card Y ≤ Fintype.card X + Fintype.card Y := Nat.le_add_left ..
  obtain ⟨U,V,u,t⟩ := h
  refine ⟨U,V,?_⟩
  rcases t with t|t
  · exact .inl ⟨t,few_pins (by omega) (by omega) a b⟩
  exact .inr ⟨t,few_pins (by omega) (by omega) b a⟩

theorem plan [Infinite F] (h : Feasible M k b) (c : F) :
    Built (trivialMotion X Y Unit) (Wired.cost (Fintype.card X + Fintype.card Y) k b)
      (fun _ => C c * polynomial M F) := by
  let Z (i : X) (j : Y) : Poly F X Y := MvPolynomial.X (i,j)
  have w : Wired Prod.fst Prod.snd Z :=
    Built.atom (fun a => .inr a) (fun _ _ => rfl)
  have a : Fintype.card X ≤ Fintype.card X + Fintype.card Y := Nat.le_add_right ..
  have d : Fintype.card Y ≤ Fintype.card X + Fintype.card Y := Nat.le_add_left ..
  obtain ⟨U,V,⟨u,v⟩|⟨u,v⟩⟩ := h
  · exact w.assemble M a d u v c
  change Built _ _ (fun _ => C c * orbit M (Function.uncurry Z))
  rw [transpose M Z]
  exact w.exchange.assemble _ d a u v c

theorem efficient [Infinite F] (P : Series I) (c : I → F)
    {z : ℕ → ℕ} (s : Moderate z)
    (h : ∀ i, Feasible (P.matrix i) k (z (P.size i))) :
    SmallRigid (P.poly c) := by
  have p := Wired.budgets s k
  refine ⟨_,p.add (p.mul p),fun i => ?_⟩
  simpa only [Fintype.card_fin,Series.size,Series.poly] using (plan (h i) (c i)).realize

theorem thin_symmetric [Infinite F] {P : Series I} (h : P.Deletions) (c : I → F) :
    SmallRigid (P.poly c) := by
  obtain ⟨k,u⟩ := h
  refine efficient (k := 2^k*2) P c ((Moderate.id.add (Moderate.const 1)).pow k) (fun i => ?_)
  simpa only [Fintype.card_fin,Series.size] using feasible (u i)

end TensorFrontier.Hom.Rectangular
