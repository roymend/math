import TensorFrontier.RectDeleteNames

/-!
# Summing only over available indices in the original rectangle

First bind a name in the square. Remove coincidences with existing
names, then remove every dummy assignment. The result stays in the
image of the square expression algebra.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]
variable [CharZero F]
variable {i : Name (n+m)} {U V S T : Finset (Name (n+m))} {p : Moves n m}
  {x y : R F (n+m)} {u v : Value n m F} {f : Term F (n+m)}

def algebra (F : Type) [Field F] [CharZero F] (n m k : ℕ) (S : Finset (Name (n+m))) :
    Subalgebra F (Value n m F) where
  carrier := {v | ∃ q, Described .circuit k S q ∧ shadow n m F q = v}
  zero_mem' := ⟨_,Described.zero,map_zero _⟩
  one_mem' := ⟨_,Described.one,map_one _⟩
  add_mem' := by
    rintro _ _ ⟨q,w,rfl⟩ ⟨s,a,rfl⟩
    exact ⟨_,w.add a,map_add ..⟩
  mul_mem' := by
    rintro _ _ ⟨q,w,rfl⟩ ⟨s,a,rfl⟩
    exact ⟨_,w.mul a (by decide),map_mul ..⟩
  algebraMap_mem' c := ⟨_,Described.const _ _ _ c,shadow_C ..⟩

theorem project (h : Described .circuit k S x) :
    shadow n m F x ∈ algebra F n m k S := ⟨_,h,rfl⟩

theorem enlarge (h : v ∈ algebra F n m k S) (sub : S ⊆ T) :
    v ∈ algebra F n m k T := by
  obtain ⟨q,a,rfl⟩ := h
  exact project (a.extend le_rfl sub)

theorem fixes (h : v ∈ algebra F n m k S) (a : Fixes S (lift p)) : move p v = v := by
  obtain ⟨q,w,rfl⟩ := h
  rw [← shadow_move,w.supports _ a]

theorem at_dummy (h : Expr .circuit k (insert i S) f) (out : i ∉ S)
    (z : Fin (n+m)) (bad : ¬ live n m (i.1,z)) :
    shadow n m F (f (Function.update (init _) i z)) ∈ algebra F n m k S := by
  obtain ⟨g,a,t⟩ := erase h {i}
  have e : insert i S \ {i} = S := by
    ext j
    by_cases u : j = i <;> simp [u,out]
  rw [e] at a
  rw [t _ (by intro j _ u;rw [mem_singleton] at u;subst j;simpa)]
  have l := a.local_eq (a := Function.update (init _) i z) (d := init _)
    (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj out) _ _)
  rw [l]
  exact project ⟨g,a,rfl⟩

def choices (n m : ℕ) (S : Finset (Name (n+m))) (i : Name (n+m)) :=
  (Sym.available S i).filter (fun z => live n m (i.1,z))

theorem choices_mem {z : Fin (n+m)} :
    z ∈ choices n m S i ↔ (i.1,z) ∉ S ∧ live n m (i.1,z) := by
  rw [choices,mem_filter,Sym.available_mem]

theorem live_sum (h : Expr .circuit k (insert i S) f) (out : i ∉ S) (b : S.card ≤ k) :
    (∑ z ∈ choices n m S i, shadow n m F (f (Function.update (init _) i z))) ∈
      algebra F n m k S := by
  have all : Described .circuit k S (collect i f (init _)) :=
    ⟨_,.bind out (by simp) (fun _ => b) h,rfl⟩
  have used : Described .circuit k S
      (∑ z ∈ Sym.usedValues S i, f (Function.update (init _) i z)) :=
    Described.sum _ _ h.at_used
  have first := project (n := n) (m := m) (all.sub used)
  unfold collect at first
  rw [← sum_sdiff (subset_univ (Sym.usedValues S i)),add_sub_cancel_right,map_sum] at first
  let D := choices n m S i
  have sub : D ⊆ Sym.available S i := filter_subset _ _
  let w (z) := shadow n m F (f (Function.update (init _) i z))
  have dummy : (∑ z ∈ Sym.available S i \ D, w z) ∈ algebra F n m k S := by
    refine (algebra F n m k S).sum_mem (fun z hz => at_dummy h out z ?_)
    obtain ⟨a,c⟩ := mem_sdiff.mp hz
    exact fun e => c (mem_filter.mpr ⟨a,e⟩)
  have step : (∑ z ∈ Sym.available S i, w z) - ∑ z ∈ Sym.available S i \ D, w z =
      ∑ z ∈ D, w z := by
    rw [sub_eq_iff_eq_add,add_comm (∑ z ∈ D, w z),sum_sdiff sub]
  exact step ▸ (algebra F n m k S).sub_mem first dummy

end Restriction

end TensorFrontier.Hom.Rectangular
