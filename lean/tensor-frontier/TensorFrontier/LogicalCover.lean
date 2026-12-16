import TensorFrontier.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# A counterexample to Conjecture 7.7 of Dawar–Pago–Seppelt

The pattern has full host order on both sides. The bottom half of its rows
are isolated. On full-order patterns, injections to host positions are
permutations. We use the exact normalization of §3.1 of arXiv:2502.06740.
-/

noncomputable section
open scoped Classical
open Finset Equiv

namespace TensorFrontier.Counting

abbrev Graph (n m : ℕ) := Fin n → Fin m → Prop
variable {n m : ℕ}

/-- Number of side-preserving automorphisms. -/
def autOrder (F : Graph n m) : ℕ :=
  ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin m),
    if ∀ i j, F i j ↔ F (σ i) (τ j) then 1 else 0

/-- Value of the subgraph polynomial on a rational input. -/
def subgraph (F : Graph n m) (X : Table n m) : ℚ :=
  (autOrder F : ℚ)⁻¹ * ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin m),
    ∏ i, ∏ j, if F i j then X (σ i) (τ j) else 1

/-- Cover by at most b vertices, in the two sorts combined. -/
def CoverLE (b : ℕ) (F : Graph n m) : Prop :=
  ∃ (s : Finset (Fin n)) (t : Finset (Fin m)), s.card + t.card ≤ b ∧
    ∀ i j, F i j → i ∈ s ∨ j ∈ t

/-- Dawar–Pago–Seppelt, Definition 7.5, for a full-order pattern. -/
def LogicalCoverLE (b : ℕ) (F : Graph n m) : Prop :=
  CoverLE b F ∨ CoverLE b (fun i j => ¬F i j)

def half (n m : ℕ) : Graph n m := fun i _ => i.val < n / 2

theorem autOrder_pos (F : Graph n m) : 0 < autOrder F := by
  unfold autOrder
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨1, mem_univ _, ?_⟩
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨1, mem_univ _, by simp⟩

theorem subgraph_relabel (F : Graph n m) (X : Table n m)
    (ρ : Perm (Fin n)) (κ : Perm (Fin m)) :
    subgraph F (fun i j => X (ρ i) (κ j)) = subgraph F X := by
  unfold subgraph
  congr 1
  refine Finset.sum_equiv (Equiv.mulLeft ρ) (by simp) ?_
  intro σ _
  refine Finset.sum_equiv (Equiv.mulLeft κ) (by simp) ?_
  intro τ _
  rfl

/-- Independent permutations of columns within each row leave the
subgraph function unchanged for this specific pattern. -/
theorem half_invariant {X Y : Table n m} (ρ : Perm (Fin n))
    (h : ∀ i, ∃ π : Perm (Fin m), ∀ j, X i j = Y (ρ i) (π j)) :
    subgraph (half n m) X = subgraph (half n m) Y := by
  unfold subgraph
  congr 1
  refine Finset.sum_equiv (Equiv.mulLeft ρ) (by simp) ?_
  intro σ _
  refine sum_congr rfl fun τ _ => prod_congr rfl fun i _ => ?_
  obtain ⟨π, hπ⟩ := h (σ i)
  refine Finset.prod_equiv ((τ.trans π).trans τ.symm) (by simp) ?_
  intro j _
  simp [half, hπ]

theorem half_width (n m : ℕ) : WidthLE 2 (subgraph (half n m)) := by
  intro X Y he
  obtain ⟨ρ, h⟩ := perm_rows he
  exact half_invariant ρ h

theorem cover_lower {b : ℕ} {F : Graph n m} (hb : CoverLE b F)
    {r : ℕ} (hr : r ≤ m) (f : Fin r → Fin n) (hf : Function.Injective f)
    (hall : ∀ i j, F (f i) j) : r ≤ b := by
  obtain ⟨s,t,hs,ht⟩ := hb
  by_cases full : ∀ j, j ∈ t
  · have he : t = univ := Finset.eq_univ_of_forall full
    rw [he, Finset.card_univ, Fintype.card_fin] at hs
    omega
  obtain ⟨j,hj⟩ := not_forall.mp full
  have hin (i : Fin r) : f i ∈ s := (ht _ _ (hall i j)).resolve_right hj
  let g : Fin r → ↥s := fun i => ⟨f i,hin i⟩
  have hg : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, Fintype.card_coe] at this
  omega

theorem half_lower (r : ℕ) {b : ℕ} (hb : LogicalCoverLE b (half (2*r) (2*r))) :
    r ≤ b := by
  rcases hb with h|h
  · let f : Fin r → Fin (2*r) := fun i => ⟨i.val, by omega⟩
    exact cover_lower h (by omega) f (fun _ _ he => Fin.ext (congrArg (@Fin.val (2*r)) he))
      (fun i j => by simp [half, f])
  · let f : Fin r → Fin (2*r) := fun i => ⟨r + i.val, by omega⟩
    have hf : Function.Injective f := by
      intro i j he
      have h := congrArg Fin.val he
      simp [f] at h
      exact Fin.ext h
    exact cover_lower h (by omega) f hf (fun i j => by simp [half, f])

/-- Conditions 2 and 1 of Conjecture 7.7 separate, already for simple
bipartite patterns on exactly n and m vertices. -/
theorem counterexample :
    ∃ F : ∀ n m, Graph n m,
      (∀ n m, WidthLE 2 (subgraph (F n m))) ∧
      ¬ ∃ b, ∀ n m, LogicalCoverLE b (F n m) :=
  ⟨half, half_width, by
    rintro ⟨b,h⟩
    exact Nat.not_succ_le_self b (half_lower (b+1) (h _ _))⟩

/-- The precise implication of the conjecture that fails. -/
theorem not_conjecture_7_7 :
    ¬ (∀ F : ∀ n m, Graph n m,
      (∃ k, ∀ n m, WidthLE k (subgraph (F n m))) →
      (∃ b, ∀ n m, LogicalCoverLE b (F n m))) := by
  obtain ⟨F, hw, hl⟩ := counterexample
  exact fun h => hl (h F ⟨2,hw⟩)

end TensorFrontier.Counting
