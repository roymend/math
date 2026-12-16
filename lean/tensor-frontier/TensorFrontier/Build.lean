import TensorFrontier.Arithmetic

/-!
# Arithmetic constructions with an explicit budget

A formula cannot reuse a computed value. A branching program can reuse
values, but can only multiply them by a scalar or a variable. Circuits
permit both operations. The semantics of these rules are proved against
the three underlying arithmetic models in separate files.
-/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier

inductive Build {F σ : Type} [Field F] (m : Model) :
    Set (MvPolynomial σ F) → ℕ → MvPolynomial σ F → Prop
  | given {A p} : p ∈ A → Build m A 0 p
  | unit (A) : Build m A 0 1
  | nil (A) : Build m A 0 0
  | add {A s t p q} : Build m A s p → Build m A t q → Build m A (s+t+1) (p+q)
  | sub {A s t p q} : Build m A s p → Build m A t q → Build m A (s+t+1) (p-q)
  | scale {A s p} (a : F) : Build m A s p → Build m A (s+1) (p * C a)
  | var {A s p} (x : σ) : Build m A s p → Build m A (s+1) (p * X x)
  | mul {A s t p q} : m ≠ .abp → Build m A s p → Build m A t q → Build m A (s+t+1) (p*q)
  | share {A s t p q} : m ≠ .formula → Build m A s p → Build m (insert p A) t q →
      Build m A (s+t) q
  | relax {A s t p} : Build m A s p → s ≤ t → Build m A t p

namespace Build
variable {F σ : Type} [Field F] {m : Model} {A B : Set (MvPolynomial σ F)}
  {p q : MvPolynomial σ F} {s t : ℕ}

theorem mono (h : Build m A s p) (sub : A ⊆ B) : Build m B s p := by
  induction h generalizing B with
  | given hp => exact given (sub hp)
  | unit => exact unit _
  | nil => exact nil _
  | add _ _ i j => exact add (i sub) (j sub)
  | sub _ _ i j => exact Build.sub (i sub) (j sub)
  | scale c _ i => exact scale c (i sub)
  | var x _ i => exact var x (i sub)
  | mul ok _ _ i j => exact mul ok (i sub) (j sub)
  | share ok _ _ i j => exact share ok (i sub) (j (Set.insert_subset_insert sub))
  | relax _ le i => exact (i sub).relax le

theorem constant (c : F) : Build m A 1 (C c) := by
  simpa using scale c (unit (m := m) A)

theorem input (x : σ) : Build m A 1 (X x) := by
  simpa using var x (unit (m := m) A)

theorem sum {I : Type} (H : Finset I) (f : I → MvPolynomial σ F)
    (h : ∀ i ∈ H, Build m A s (f i)) :
    Build m A (H.card*(s+1)) (∑ i ∈ H, f i) := by
  induction H using Finset.induction_on with
  | empty => simpa using nil (m := m) A
  | @insert i H hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact ((h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))).relax
      (by omega)

theorem list {I : Type} (L : List I) (f : I → MvPolynomial σ F)
    (h : ∀ i, Build m A s (f i)) :
    Build m A (L.length*(s+1)) (L.map f).sum := by
  induction L with
  | nil => simpa using nil (m := m) A
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact ((h i).add ih).relax (by omega)

theorem product {I : Type} (ok : m ≠ .abp) (H : Finset I) (f : I → MvPolynomial σ F)
    (h : ∀ i ∈ H, Build m A s (f i)) :
    Build m A (H.card*(s+1)) (∏ i ∈ H, f i) := by
  induction H using Finset.induction_on with
  | empty => simpa using unit (m := m) A
  | @insert i H hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact (mul ok (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))).relax
      (by omega)

theorem bundle {I : Type} (ok : m ≠ .formula) (H : Finset I) (f : I → MvPolynomial σ F)
    (h : ∀ i ∈ H, Build m A s (f i)) (g : Build m (A ∪ f '' (H : Set I)) t p) :
    Build m A (H.card*s + t) p := by
  induction H using Finset.induction_on generalizing t with
  | empty => simpa using g
  | @insert i H hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul,add_assoc]
    apply ih (fun j hj => h j (mem_insert_of_mem hj))
    apply share ok ((h i (mem_insert_self ..)).mono Set.subset_union_left)
    simpa only [coe_insert,Set.image_insert_eq,Set.union_insert] using g

theorem all {I : Type} [Fintype I] (ok : m ≠ .formula) (f : I → MvPolynomial σ F)
    (h : ∀ i, Build m A s (f i)) (g : Build m (A ∪ Set.range f) t p) :
    Build m A (Fintype.card I*s + t) p := by
  rw [← card_univ]
  exact bundle ok univ f (fun i _ => h i) (by simpa using g)

theorem supply (f : Build m A s p) (g : Build m A t q)
    (a : F) : Build m A (s+t+2) (C a * p + q) := by
  rw [mul_comm (C a)]
  exact ((scale a f).add g).relax (by omega)

end Build
end TensorFrontier
