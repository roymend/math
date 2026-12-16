import TensorFrontier.RectExchange

/-!
# Averaging within the two original symmetric groups

Forgetting one name preserves the average under any smaller
set of fixed names. Iteration suffices to descend to any
subset of the live names, including the empty set.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]
variable {i : Name (n+m)} {U V S T : Finset (Name (n+m))} {p : Moves n m}
  {x y : R F (n+m)} {u v : Value n m F} {f : Term F (n+m)}

def rotation (p : Moves n m) : Value n m F →ₐ[F] Value n m F where
  toFun := move p
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def subgroup (n m : ℕ) (S : Finset (Name (n+m))) :=
  univ.filter (fun p : Moves n m => Fixes S (lift p))

theorem member : p ∈ subgroup n m S ↔ Fixes S (lift p) := by simp [subgroup]

def average (n m : ℕ) (S : Finset (Name (n+m))) :
    Value n m F →ₗ[F] Value n m F :=
  ((subgroup n m S).card : F)⁻¹ •
    ∑ p ∈ subgroup n m S, (rotation p).toLinearMap

theorem formula (S : Finset (Name (n+m))) (v : Value n m F) :
    average n m S v =
      ((subgroup n m S).card : F)⁻¹ • ∑ p ∈ subgroup n m S, move p v := by
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

theorem shifted (h : Fixes S (lift p)) (v : Value n m F) :
    average n m S (move p v) = average n m S v := by
  rw [formula,formula]
  apply congrArg (_ • ·)
  refine sum_nbij' (· * p) (· * p⁻¹) ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ => rfl)
  · intro q hq
    rw [member,map_mul]
    exact (member.mp hq).mul h
  intro q hq
  rw [member,map_mul,map_inv]
  exact (member.mp hq).mul h.inv

variable [CharZero F]

theorem constant_mean {I : Type} {L : Finset I} (ne : L.Nonempty)
    {w : I → Value n m F} (eq : ∀ j ∈ L, w j = v) :
    (L.card : F)⁻¹ • ∑ j ∈ L, w j = v := by
  have e : (L.card : F) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne'
  rw [sum_congr rfl eq,sum_const,← Nat.cast_smul_eq_nsmul F,inv_smul_smul₀ e]

theorem stays (h : ∀ p : Moves n m, Fixes S (lift p) → move p v = v) :
    average n m S v = v := by
  rw [formula]
  exact constant_mean ⟨1,member.mpr (by rw [map_one];exact Fixes.one _)⟩
    (fun p e => h _ (member.mp e))

theorem descend (sub : S ⊆ T) (a : Active n m T) (e : live n m i)
    (out : i ∉ T) (b : T.card ≤ k) (h : v ∈ algebra F n m k (insert i T)) :
    ∃ w ∈ algebra F n m k T, average n m S w = average n m S v := by
  obtain ⟨q,⟨f,h,rfl⟩,rfl⟩ := h
  let J := choices n m T i
  refine ⟨_,(algebra F n m k T).smul_mem (live_sum h out b) (J.card : F)⁻¹,?_⟩
  rw [map_smul,map_sum]
  refine constant_mean ⟨i.2,choices_mem.mpr ⟨out,e⟩⟩ (fun z hz => ?_)
  obtain ⟨p,t,r⟩ := exchange a e out hz
  rw [changed h out t r,shifted (t.sub sub)]

theorem eliminate (sub : S ⊆ T) (a : Active n m T) (b : T.card ≤ k)
    (h : v ∈ algebra F n m k T) : average n m S v ∈ algebra F n m k S := by
  induction T using Finset.strongInductionOn generalizing v with
  | _ T ih =>
    by_cases l : T ⊆ S
    · have eq := Subset.antisymm sub l
      subst T
      rwa [stays (fun _ e => fixes h e)]
    obtain ⟨i,hi,no⟩ := not_subset.mp l
    have w : S ⊆ T.erase i := fun _ hx =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hx no,sub hx⟩
    have live' : Active n m (T.erase i) := fun j hj => a j (mem_erase.mp hj).2
    have d := (card_le_card (erase_subset i T)).trans b
    obtain ⟨y,mv,r⟩ := descend w live' (a _ hi) (notMem_erase _ _) d
      (v := v) (by rwa [insert_erase hi])
    rw [← r]
    exact ih _ (erase_ssubset hi) w live' d mv

end Restriction

end TensorFrontier.Hom.Rectangular
