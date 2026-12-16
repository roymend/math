import TensorFrontier.Fill

/-! # Multiplication across independent pieces -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

open MvPolynomial
variable {n : ℕ} (K : Type) [Field K]

def join (g : Val A n) (j : Val B n) : Val (A ∪ B) n := fun v =>
  if h : v.val ∈ A then g ⟨_,h⟩
  else j ⟨_,(mem_union.mp v.property).resolve_left h⟩

def joinEq (h : Disjoint A B) : Val A n × Val B n ≃ Val (A ∪ B) n where
  toFun z := join z.1 z.2
  invFun z :=
    (fun v => z ⟨v.val,mem_union_left _ v.property⟩,
     fun w => z ⟨w.val,mem_union_right _ w.property⟩)
  left_inv z := by
    apply Prod.ext
    · funext v
      simp [join,v.property]
    · funext w
      simp [join,disjoint_right.mp h w.property]
  right_inv z := by
    funext v
    simp only [join]
    split <;> rfl

theorem Apart.live_disjoint (h : Apart A B) : Disjoint (A ∪ boundary A) B := by
  apply disjoint_union_left.mpr
  refine ⟨h.1,disjoint_left.mpr ?_⟩
  intro x hx hb
  obtain ⟨_,y,hy,adj⟩ := boundary_iff.mp hx
  exact h.2 _ hy _ hb adj.symm

theorem Apart.no_shared (h : Apart A B) : Disjoint (touching A) (touching B) := by
  apply disjoint_left.mpr
  intro e he hb
  obtain ⟨l,r⟩ := ends_live he
  exact (touches.mp hb).elim (disjoint_left.mp h.live_disjoint l)
    (disjoint_left.mp h.live_disjoint r)

theorem joined_first (h : Apart A B) (f : P.V → Fin n) (g : Val A n) (j : Val B n) :
    mon K (fill f (join g j)) (touching A) = mon K (fill f g) (touching A) := by
  apply mon_congr
  intro v hv
  have hb := disjoint_left.mp h.live_disjoint hv
  by_cases ha : v ∈ A
  · rw [fill_in _ _ (mem_union_left _ ha),fill_in _ _ ha]
    simp [join,ha]
  · rw [fill_out _ _ (by simp [ha,hb]),fill_out _ _ ha]

theorem joined_second (h : Apart A B) (f : P.V → Fin n) (g : Val A n) (j : Val B n) :
    mon K (fill f (join g j)) (touching B) = mon K (fill f j) (touching B) := by
  apply mon_congr
  intro v hv
  have ha := disjoint_left.mp h.symm.live_disjoint hv
  by_cases hb : v ∈ B
  · rw [fill_in _ _ (mem_union_right _ hb),fill_in _ _ hb]
    simp [join,ha]
  · rw [fill_out _ _ (by simp [ha,hb]),fill_out _ _ hb]

theorem value_split (h : Apart A B) (f : P.V → Fin n) :
    value K (A ∪ B) f = value K A f * value K B f := by
  rw [value,← (joinEq h.1).sum_comp,Fintype.sum_prod_type,value,value,sum_mul]
  apply sum_congr rfl
  intro g _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [touching_union]
  exact (prod_union h.no_shared).trans (congrArg₂ (· * ·)
    (joined_first K h f g j) (joined_second K h f g j))

end Pattern
end TensorFrontier.Hom
