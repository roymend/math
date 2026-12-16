import TensorFrontier.PairedPermutations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Count

/-!
# Comparing evaluations of symmetric gate data

Each child can use a different bijection on the completions of a
partial placement. We count the occurrences of each value over all
completions and cancel a positive integer. This argument also works
for multiplication gates and does not divide in the coefficient field.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

abbrev Value (n m : ℕ) (F : Type) := Counting.Table n m → F

open Counting.Play
variable {n m d : ℕ} {X Y : Counting.Table n m} {S : Finset (Fin d)} {e f : Counting.Env d n m}
  {U L : Finset (Fin n)} {V R : Finset (Fin m)} {p r : Moves n m}

variable {F : Type} {l t : ℕ}

def atMove (X : Counting.Table n m) (p : Moves n m) (v : Value n m F) :=
  v (fun i j => X (p.1 i) (p.2 j))

def Local (d : ℕ) (U : Finset (Fin n)) (V : Finset (Fin m)) (v : Value n m F) :=
  ∀ {X Y p r}, Paired d X Y U V p r → atMove X p v = atMove Y r v

def Visible (d l t : ℕ) (v : Value n m F) :=
  ∃ U V, U.card ≤ l ∧ V.card ≤ t ∧ Local d U V v

def inputs (B : Multiset (Value n m F)) (X : Counting.Table n m) (p : Moves n m) :=
  B.map (atMove X p)

def Stable (U : Finset (Fin n)) (V : Finset (Fin m)) (B : Multiset (Value n m F)) :=
  ∀ X p r, Agrees U V p r → inputs B X p = inputs B X r

def tally (U : Finset (Fin n)) (V : Finset (Fin m))
    (X : Counting.Table n m) (p : Moves n m) (B : Multiset (Value n m F)) (z : F) :=
  ∑ g : Moves n m, if Agrees U V p g then (inputs B X g).count z else 0

theorem cons_tally (X : Counting.Table n m) (p : Moves n m) (v : Value n m F)
    (B : Multiset (Value n m F)) (z : F) :
    tally U V X p (v ::ₘ B) z =
      (∑ g, if Agrees U V p g then (if atMove X g v = z then 1 else 0) else 0) +
      tally U V X p B z := by
  unfold tally
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  simp only [inputs,Multiset.map_cons,Multiset.count_cons]
  split_ifs <;> simp_all [eq_comm,add_comm]

theorem totals {B : Multiset (Value n m F)} (a : U.card ≤ l) (b : V.card ≤ t)
    (room : 3*(l+t) ≤ d) (h : Paired d X Y U V p r)
    (all : ∀ v ∈ B, Visible d l t v) (z : F) :
    tally U V X p B z = tally U V Y r B z := by
  induction B using Multiset.induction_on with
  | empty => simp [tally,inputs]
  | cons v B ih =>
    obtain ⟨L,R,u,w,ok⟩ := all v (Multiset.mem_cons_self ..)
    obtain ⟨ψ,t⟩ := couple h L R (by omega)
    rw [cons_tally,cons_tally,ih (fun y hy => all _ (Multiset.mem_cons_of_mem hy))]
    refine congrArg (· + _) (Fintype.sum_equiv ψ _ _ fun g => ?_)
    simp only [(t g).1,ok (t g).2]

def ways (U : Finset (Fin n)) (V : Finset (Fin m)) (p : Moves n m) :=
  ∑ g, if Agrees U V p g then (1:ℕ) else 0

theorem ways_pos (U : Finset (Fin n)) (V : Finset (Fin m)) (p : Moves n m) :
    0 < ways U V p := by
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨p,mem_univ _,?_⟩
  rw [ite_eq_left (show Agrees U V p p from ⟨fun _ _ => rfl,fun _ _ => rfl⟩)]
  decide

theorem Stable.factor {B : Multiset (Value n m F)} (h : Stable U V B) (X : Counting.Table n m)
    (p : Moves n m) (z : F) :
    tally U V X p B z = ways U V p * (inputs B X p).count z := by
  unfold ways tally
  rw [sum_mul]
  refine sum_congr rfl fun g _ => ?_
  by_cases e : Agrees U V p g
  · rw [ite_eq_left e,ite_eq_left e,one_mul,h _ _ _ e]
  · simp [e]

theorem compare_gate {B : Multiset (Value n m F)} (a : U.card ≤ l) (b : V.card ≤ t)
    (room : 3*(l+t) ≤ d) (s : Stable U V B) (all : ∀ v ∈ B, Visible d l t v)
    (h : Paired d X Y U V p r) :
    inputs B X p = inputs B Y r := by
  obtain ⟨ψ,w⟩ := couple h ∅ ∅ (by simp;omega)
  have eq : ways U V p = ways U V r :=
    Fintype.sum_equiv ψ _ _ fun g => if_congr (w g).1 rfl rfl
  apply Multiset.ext.mpr
  intro z
  have e := totals a b room h all z
  rw [s.factor,s.factor,eq] at e
  exact Nat.eq_of_mul_eq_mul_left (ways_pos ..) e

end TensorFrontier.Hom.Rectangular
