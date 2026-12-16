import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

/-!
# Row and column symmetries and finite support

A name is a row or column index, with its sort retained. All actions in
this section are on data, so an action on gates need not be chosen.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

abbrev Name (n : ℕ) := Bool × Fin n
abbrev Γ (n : ℕ) := Bool → Equiv.Perm (Fin n)

variable {n : ℕ} {S T U : Finset (Name n)} {i j : Name n} {π ρ : Γ n}

def ix (π : Γ n) (i : Name n) : Name n := (i.1, π i.1 i.2)

@[simp] theorem side (π : Γ n) (i : Name n) : (ix π i).1 = i.1 := rfl
@[simp] theorem ix_one (i : Name n) : ix 1 i = i := rfl
theorem ix_mul (π ρ : Γ n) (i : Name n) : ix (π * ρ) i = ix π (ix ρ i) := rfl

@[simp] theorem ix_inv (π : Γ n) (i : Name n) : ix π⁻¹ (ix π i) = i := by
  rw [← ix_mul,inv_mul_cancel,ix_one]
@[simp] theorem inv_ix (π : Γ n) (i : Name n) : ix π (ix π⁻¹ i) = i := by
  rw [← ix_mul,mul_inv_cancel,ix_one]

theorem ix_injective (π : Γ n) : Function.Injective (ix π) :=
  Function.LeftInverse.injective (ix_inv π)

def Fixes (S : Finset (Name n)) (π : Γ n) := ∀ i ∈ S, ix π i = i

theorem Fixes.one (S : Finset (Name n)) : Fixes S 1 := fun _ _ => rfl
theorem Fixes.empty (π : Γ n) : Fixes ∅ π := by simp [Fixes]

theorem Fixes.mul (a : Fixes S π) (b : Fixes S ρ) : Fixes S (π*ρ) :=
  fun i hi => by rw [ix_mul,b i hi,a i hi]

theorem Fixes.inv (a : Fixes S π) : Fixes S π⁻¹ :=
  fun i hi => by simpa only [a i hi] using ix_inv π i

theorem Fixes.sub (a : Fixes S π) (h : T ⊆ S) : Fixes T π := fun i hi => a i (h hi)

theorem Fixes.join (a : Fixes S π) (b : Fixes T π) : Fixes (S ∪ T) π :=
  fun i hi => (mem_union.mp hi).elim (a i) (b i)

theorem Fixes.adjoin (a : Fixes S π) (hi : ix π i = i) : Fixes (insert i S) π := by
  intro j hj
  rcases mem_insert.mp hj with rfl|h
  · exact hi
  · exact a _ h

def switch (i j : Name n) : Γ n :=
  fun b => if b = i.1 then Equiv.swap i.2 j.2 else 1

theorem switch_at (h : i.1 = j.1) : ix (switch i j) i = j := by
  simp [ix,switch,h]

theorem switch_off {u : Name n} (h : i.1 = j.1) (a : u ≠ i) (b : u ≠ j) :
    ix (switch i j) u = u := by
  by_cases e : u.1 = i.1
  · have ne : u.2 ≠ i.2 := fun t => a (Prod.ext e t)
    have nf : u.2 ≠ j.2 := fun t => b (Prod.ext (e.trans h) t)
    refine Prod.ext rfl ?_
    simp [ix,switch,e,Equiv.swap_apply_of_ne_of_ne ne nf]
  · simp [ix,switch,e]

theorem switch_fixes (h : i.1 = j.1) (a : i ∉ S) (b : j ∉ S) :
    Fixes S (switch i j) :=
  fun _ hm => switch_off h (ne_of_mem_of_not_mem hm a) (ne_of_mem_of_not_mem hm b)

theorem fresh (S : Finset (Name n)) (small : S.card < n) (b : Bool) :
    ∃ i ∉ S, i.1 = b := by
  let T := (univ : Finset (Fin n)).image (fun i => (b,i))
  have eq : T.card = n := by
    unfold T
    rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),
      card_univ,Fintype.card_fin]
  obtain ⟨i,hi,h⟩ := exists_mem_notMem_of_card_lt_card (small.trans_eq eq.symm)
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact ⟨_,h,rfl⟩

/-- Explicit action, allowing several actions on the same type. -/
structure Action (n : ℕ) (α : Type) where
  move : Γ n → α → α
  one : ∀ x, move 1 x = x
  mul : ∀ π ρ x, move (π*ρ) x = move π (move ρ x)

namespace Action
variable {n : ℕ} {S T U : Finset (Name n)} {i j : Name n} {π ρ : Γ n}
variable {α : Type} {A : Action n α} {x : α}

@[simp] theorem undo (A : Action n α) (π : Γ n) (x : α) :
    A.move π⁻¹ (A.move π x) = x := by rw [← A.mul,inv_mul_cancel,A.one]

@[simp] theorem redo (A : Action n α) (π : Γ n) (x : α) :
    A.move π (A.move π⁻¹ x) = x := by rw [← A.mul,mul_inv_cancel,A.one]

theorem inj (A : Action n α) (π : Γ n) : Function.Injective (A.move π) :=
  Function.LeftInverse.injective (A.undo π)

def Supports (A : Action n α) (S : Finset (Name n)) (x : α) :=
  ∀ π : Γ n, Fixes S π → A.move π x = x

theorem Supports.larger (h : A.Supports S x) (le : S ⊆ T) : A.Supports T x :=
  fun _ hp => h _ (hp.sub le)

theorem Supports.transport (h : A.Supports S x) (π : Γ n) :
    A.Supports (S.image (ix π)) (A.move π x) := by
  intro ρ hr
  have fix : Fixes S (π⁻¹ * ρ * π) := by
    intro i hi
    rw [ix_mul,ix_mul,hr _ (mem_image_of_mem _ hi),ix_inv]
  simpa only [A.mul,A.redo] using congrArg (A.move π) (h _ fix)

def orbit (A : Action n α) (S : Finset (Name n)) (x : α) :=
  (univ.filter (Fixes S)).image (fun π => A.move π x)

theorem mem_orbit {y : α} :
    y ∈ A.orbit S x ↔ ∃ π, Fixes S π ∧ A.move π x = y := by simp [orbit]

theorem self (A : Action n α) (S : Finset (Name n)) (x : α) : x ∈ A.orbit S x :=
  mem_orbit.mpr ⟨1,.one _,A.one _⟩

theorem smaller (A : Action n α) (le : T ⊆ S) (x : α) :
    A.orbit S x ⊆ A.orbit T x := by
  intro y hy
  obtain ⟨p,hp,e⟩ := mem_orbit.mp hy
  exact mem_orbit.mpr ⟨p,hp.sub le,e⟩

end Action

end TensorFrontier.Hom.Sym
