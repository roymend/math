import TensorFrontier.OneName
import TensorFrontier.SymmetricProducts

/-!
# Multiplication without increasing the number of live names

The multipliers of a space of expressions form an algebra even when
the space itself need not be closed under multiplication. This lets
Newton's identities handle product gates in all three models at once.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {i j : Name n} {f g : Term F n} {p q : R F n}

def multipliers (F : Type) [Field F] (m : Model) (k : ℕ) (S : Finset (Name n)) :
    Subalgebra F (R F n) where
  carrier := {u | ∀ q, Scoped m k S q → Scoped m k S (q*u)}
  zero_mem' := by
    intro q _
    rw [mul_zero]
    exact Described.zero
  one_mem' := by
    intro q h
    rwa [mul_one]
  add_mem' := by
    intro u v a b q h
    rw [mul_add]
    exact Described.add (a q h) (b q h)
  mul_mem' := by
    intro u v a b q h
    rw [← mul_assoc]
    exact b _ (a q h)
  algebraMap_mem' := by
    intro c q h
    rw [mul_comm,algebraMap_eq]
    exact Described.scale h c

theorem mem_multipliers : p ∈ multipliers F m k S ↔
    ∀ q, Scoped m k S q → Scoped m k S (q*p) := Iff.rfl

theorem scoped_of_mem (h : p ∈ multipliers F m k S) : Scoped m k S p := by
  simpa only [one_mul] using mem_multipliers.mp h 1 Described.one

theorem Scoped.pow (h : Scoped m k S p) (no : m ≠ .abp) (d : ℕ) :
    Scoped m k S (p^d) := by
  induction d with
  | zero => rw [pow_zero]; exact Described.one
  | succ d ih =>
    rw [pow_succ]
    exact Described.mul ih h no

theorem input_pack (v : Input F n) :
    ∃ T : Finset (Name n), T.card ≤ 2 ∧
      ∀ {m : Model} {k : ℕ} {U : Finset (Name n)}, T ⊆ U → leaf v ∈ multipliers F m k U := by
  cases v with
  | inl c =>
    refine ⟨∅,by simp,?_⟩
    intro m k U _
    exact (multipliers F m k U).algebraMap_mem c
  | inr z =>
    refine ⟨{(false,z.1),(true,z.2)},(card_insert_le ..).trans (by simp),?_⟩
    intro m k U sub
    apply mem_multipliers.mpr
    intro q h
    exact Described.times (z := z) h (sub (by simp)) (sub (by simp))

variable [CharZero F]

theorem input_power (r : ℕ) (v : Input F n) (bound : S.card + 2 ≤ k) :
    avg S (leaf v ^ r) ∈ multipliers F m k S := by
  obtain ⟨T,b,h⟩ := input_pack v
  have c : (S ∪ T).card ≤ k := (card_union_le ..).trans (by omega)
  have a := (multipliers F m k (S ∪ T)).pow_mem (h subset_union_right) r
  by_cases ab : m = .abp
  · apply mem_multipliers.mpr
    intro q hq
    rw [← avg_mul (Described.supports hq)]
    exact Scoped.average subset_union_left c (mem_multipliers.mp a q
      (Described.extend hq (by simp [budgetAt,ab]) subset_union_left))
  have f := Scoped.average subset_union_left c (scoped_of_mem a)
  exact mem_multipliers.mpr fun q hq => Described.mul hq f ab

theorem power_average {L : Multiset (R F n)}
    (h : (moves F n).bag.Supports S L) (r : ℕ) :
    (L.map (fun p => avg S (p^r))).sum = (L.map (fun p => p^r)).sum := by
  rw [← avg_msum S L (fun p => p^r)]
  apply avg_fixed
  intro π hp
  change rename (atCell π) _ = _
  rw [map_multiset_sum,Multiset.map_map]
  have eq : L.map ((moves F n).move π) = L := h _ hp
  have same := congrArg (Multiset.map (fun p => p^r)) eq
  rw [Multiset.map_map] at same
  apply congrArg Multiset.sum
  refine Eq.trans ?_ same
  apply Multiset.map_congr rfl
  intro p _
  exact map_pow _ _ _

theorem product_member {L : Multiset (R F n)}
    (h : (moves F n).bag.Supports S L)
    (ok : ∀ p ∈ L, ∀ r : ℕ, avg S (p^r) ∈ multipliers F m k S) :
    L.prod ∈ multipliers F m k S := by
  apply product_of_powers
  intro r
  rw [← power_average h]
  have aux (M : Multiset (R F n)) (good : ∀ p ∈ M,
      avg S (p^r) ∈ multipliers F m k S) :
      (M.map (fun p => avg S (p^r))).sum ∈ multipliers F m k S := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons p M ih =>
      rw [Multiset.map_cons,Multiset.sum_cons]
      exact (multipliers F m k S).add_mem (good _ (Multiset.mem_cons_self ..))
        (ih fun _ e => good _ (Multiset.mem_cons_of_mem e))
  exact aux _ fun _ e => ok _ e _

theorem sum_scoped {L : Multiset (R F n)}
    (h : (moves F n).bag.Supports S L)
    (ok : ∀ p ∈ L, Scoped m k S (avg S p)) :
    Scoped m k S L.sum := by
  have e : (L.map (avg S)).sum = L.sum := by
    simpa using power_average h 1
  rw [← e]
  exact Described.msum _ ok


end TensorFrontier.Hom.Sym
