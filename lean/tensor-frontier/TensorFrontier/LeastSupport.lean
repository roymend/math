import TensorFrontier.Symmetry
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Small supports are canonical

If S and T both support the same object and their union is small,
a name of S outside T can be dropped. One spare name of that sort
suffices, irrespective of the action.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

namespace Action
variable {n : ℕ} {S T U : Finset (Name n)} {i j : Name n} {π ρ : Γ n}
variable {α : Type} {A : Action n α} {x : α}

theorem Supports.erase (hs : A.Supports S x) (ht : A.Supports T x)
    (small : S.card + T.card < n) (h : i ∈ S) (miss : i ∉ T) :
    A.Supports (S.erase i) x := by
  intro π hp
  by_cases e : ix π i = i
  · exact hs _ (by simpa only [insert_erase h] using hp.adjoin e)
  have out : ix π i ∉ S := by
    intro hin
    have eq := hp _ (mem_erase.mpr ⟨e,hin⟩)
    exact e (ix_injective π eq)
  obtain ⟨z,hz,b⟩ := fresh (S ∪ T) ((card_union_le ..).trans_lt small) i.1
  have zS : z ∉ S := fun a => hz (mem_union_left _ a)
  have zT : z ∉ T := fun a => hz (mem_union_right _ a)
  let ρ := switch z (ix π i) * switch i z
  have moved : ix ρ i = ix π i := by
    rw [show ρ = switch z (ix π i) * switch i z from rfl,
      ix_mul,switch_at b.symm,switch_at (b.trans (side π i).symm)]
  have first := switch_fixes (b.trans (side π i).symm) zS out
  have fixed : Fixes (S.erase i) ρ :=
    (first.sub (erase_subset ..)).mul (switch_fixes b.symm (notMem_erase _ _)
      (fun hh => zS (mem_of_mem_erase hh)))
  have sym : A.move ρ x = x := by
    unfold ρ
    rw [A.mul,ht _ (switch_fixes b.symm miss zT),hs _ first]
  have both : Fixes S (ρ⁻¹ * π) := by
    have a : ix (ρ⁻¹ * π) i = i := by rw [ix_mul,← moved,ix_inv]
    simpa only [insert_erase h] using (fixed.inv.mul hp).adjoin a
  have same := congrArg (A.move ρ) (hs _ both)
  simpa only [A.mul,A.redo,sym] using same

structure Least (A : Action n α) (S : Finset (Name n)) (x : α) : Prop where
  supports : A.Supports S x
  min : ∀ T, A.Supports T x → S.card ≤ T.card

theorem least (A : Action n α) (x : α) : ∃ S, A.Least S x := by
  let R := univ.filter (fun U => A.Supports U x)
  have full : A.Supports univ x := by
    intro π hp
    have eq : π = 1 := by
      funext b
      apply Equiv.ext
      intro j
      exact congrArg Prod.snd (hp (b,j) (mem_univ _))
    rw [eq,A.one]
  obtain ⟨S,hs,h⟩ := exists_min_image R card ⟨_,mem_filter.mpr ⟨mem_univ _,full⟩⟩
  exact ⟨S,(mem_filter.mp hs).2,fun T ht => h T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem Least.sub (ls : A.Least S x) (ht : A.Supports T x)
    (small : S.card + T.card < n) : S ⊆ T := by
  intro i hi
  by_contra ho
  exact (card_erase_lt_of_mem hi).not_ge (ls.min _ (ls.supports.erase ht small hi ho))

theorem Least.transport (ls : A.Least S x) (π : Γ n) :
    A.Least (S.image (ix π)) (A.move π x) := by
  refine ⟨ls.supports.transport π,fun T ht => ?_⟩
  have h := ht.transport π⁻¹
  rw [A.undo] at h
  exact card_image_le.trans ((ls.min _ h).trans card_image_le)

theorem Least.same (ls : A.Least S x) (small : S.card + S.card < n)
    (e : A.move π x = A.move ρ x) : S.image (ix π) = S.image (ix ρ) := by
  have h := ls.transport π
  rw [e] at h
  have u := ls.transport ρ
  exact Subset.antisymm
    (h.sub u.supports ((Nat.add_le_add card_image_le card_image_le).trans_lt small))
    (u.sub h.supports ((Nat.add_le_add card_image_le card_image_le).trans_lt small))

end Action

end TensorFrontier.Hom.Sym
