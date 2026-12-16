import PrimeBounds.Charge
import PrimeBounds.Readout

/-! # A stopping rule for the ordered expansion

The list of cuts is independent of the circuit. If a live set becomes
a true prefix by adding a marker, the preceding set must already have
been the preceding true prefix. This is the only ordering property used.
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {J L : Type} {d : ℕ}

variable [Fintype J] [DecidableEq J] (σ : J ≃ Fin d)

structure Strategy (C : Finset (Cut J)) where
  live : Finset J → Prop
  start : live ∅
  pairs : ∀ i j, i ≠ j → Cut.pair i j ∈ C
  step : ∀ P i, live P → i ∉ P →
    Cut.single P i ∈ C ∨ Cut.split (insert i P) ∈ C ∨
    (live (insert i P) ∧ ∀ t < d,
      insert i P = past σ (t+1) → P = past σ t ∧ (σ i).val = t)

def Safe (P : Finset J) (slot : ℕ) : Prop :=
  ∀ t ≤ d, P = past σ t → t ≤ slot ∧ t < d

omit [DecidableEq J] in
@[simp] theorem past_all : past σ d = Finset.univ := by ext i; simp

omit [DecidableEq J] in
theorem safe_empty (h : 0 < d) (slot : ℕ) : Safe σ ∅ slot := by
  intro t _ he
  obtain ⟨i,hi⟩ := at_step σ h
  have hm : i ∉ past σ t := he ▸ Finset.notMem_empty i
  simp [hi] at hm
  omega

variable {σ} {P : Finset J} {a b : ℕ}

omit [DecidableEq J] in
theorem Safe.mono (h : Safe σ P a) (hab : a ≤ b) : Safe σ P b := by
  intro t ht he
  exact ⟨(h t ht he).1.trans hab,(h t ht he).2⟩

theorem Safe.missing (h : Safe σ P a) : Pᶜ.Nonempty := by
  by_contra hn
  have hp : P = Finset.univ := by
    ext i
    simp
    by_contra h'
    exact hn ⟨i,Finset.mem_compl.mpr h'⟩
  exact lt_irrefl _ (h d le_rfl (hp.trans (past_all σ).symm)).2

theorem Safe.step (h : Safe σ P a) {i : J} (ha : a < d) (ne : (σ i).val ≠ a)
    (hp : ∀ t < d, insert i P = past σ (t+1) → P = past σ t ∧ (σ i).val = t) :
    Safe σ (insert i P) a := by
  rintro (_|t) ht he
  · omega
  obtain ⟨eq,e⟩ := hp t ht he
  have := (h t (by omega) eq).1
  omega

end Solve
end Circuit
end PrimeBounds
