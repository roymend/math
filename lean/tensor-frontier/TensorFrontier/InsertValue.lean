import TensorFrontier.Fill

/-! # Summation over a single new root -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

open MvPolynomial
variable {n : ℕ} (K : Type) [Field K]

def extend (i : Fin n) (g : Val U n) (v : ↥(insert x U)) :=
  if h : v.val ∈ U then g ⟨_,h⟩ else i

def extendEq (no : x ∉ U) : Fin n × Val U n ≃ Val (insert x U) n where
  toFun z := extend z.1 z.2
  invFun g := (g ⟨x,mem_insert_self ..⟩,fun v => g ⟨v.val,mem_insert_of_mem v.property⟩)
  left_inv z := by
    apply Prod.ext
    · simp [extend,no]
    · funext v
      simp [extend,v.property]
  right_inv g := by
    funext v
    simp only [extend]
    split
    · rfl
    · rename_i h
      exact congrArg g (Subtype.ext ((mem_insert.mp v.property).resolve_right h).symm)

theorem fill_extend (no : x ∉ U) (f : P.V → Fin n) (i : Fin n) (g : Val U n) :
    fill f (extend (x := x) i g) = fill (Function.update f x i) g := by
  funext v
  by_cases hv : v ∈ U
  · simp [fill,extend,hv]
  · by_cases eq : v = x
    · subst v
      simp [fill,extend,no]
    · simp [fill,hv,eq]

def newEdges (x : P.V) (U : Finset P.V) := touching (insert x U) \ touching U

theorem mon_extend (no : x ∉ U) (f : P.V → Fin n) (i : Fin n) (g : Val U n) :
    mon K (fill f (extend (x := x) i g)) (touching (insert x U)) =
    mon K (fill (Function.update f x i) g) (touching U) *
    mon K (Function.update f x i) (newEdges x U) := by
  rw [fill_extend no]
  have cut : touching U ∪ newEdges x U = touching (insert x U) :=
    union_sdiff_of_subset (touching_mono (subset_insert ..))
  rw [← cut,mon,prod_union (show Disjoint (touching U) (newEdges x U) from disjoint_sdiff_self_right)]
  apply congrArg (fun z => mon K (fill (Function.update f x i) g) (touching U) * z)
  apply prod_congr rfl
  intro e he
  have h := mt touches.mpr (mem_sdiff.mp he).2
  rw [fill_out _ _ (fun z => h (Or.inl z)),fill_out _ _ (fun z => h (Or.inr z))]

theorem value_insert (no : x ∉ U) (f : P.V → Fin n) :
    value K (insert x U) f =
      ∑ i, value K U (Function.update f x i) * mon K (Function.update f x i) (newEdges x U) := by
  rw [value,← (extendEq no).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [value,sum_mul]
  exact sum_congr rfl fun g _ => mon_extend K no f i g

end Pattern
end TensorFrontier.Hom
