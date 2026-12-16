import TensorFrontier.Roles

/-! # Zero padding into the host. No isolated vertices are essential here. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern

variable (P : Pattern) {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]

theorem hom_vertices (X : I → I → R) :
    P.hom X =
      ∑ x : P.V → I, ∏ e, X (x (.inl (P.left e))) (x (.inr (P.right e))) := by
  rw [hom,← Fintype.sum_prod_type',← (Equiv.sumArrowEquivProdArrow P.L P.R I).sum_comp]
  rfl

variable (f : I ↪ J) (X : I → I → R)

def pad (i j : J) : R :=
  if h : ∃ a b, f a = i ∧ f b = j then X h.choose h.choose_spec.choose else 0

omit [Fintype J] in
theorem pad_apply (i j : I) : pad f X (f i) (f j) = X i j := by
  unfold pad
  split
  · rename_i h
    exact congrArg₂ X (f.injective h.choose_spec.choose_spec.1)
      (f.injective h.choose_spec.choose_spec.2)
  · rename_i no
    exact (no ⟨i,j,rfl,rfl⟩).elim

theorem hom_pad : P.hom (pad f X) = P.hom X := by
  rw [hom_vertices,hom_vertices]
  let T (x : P.V → J) := ∏ e, pad f X (x (.inl (P.left e))) (x (.inr (P.right e)))
  let lift (x : P.V → I) := f ∘ x
  have hit (y : P.V → J) (hy : T y ≠ 0) : ∃ x, lift x = y := by
    have ok (e : P.E) : ∃ a b, f a = y (.inl (P.left e)) ∧ f b = y (.inr (P.right e)) := by
      by_contra no
      exact hy (prod_eq_zero (mem_univ e) (dite_eq_right no))
    have all (v : P.V) : ∃ u, f u = y v := by
      obtain ⟨⟨e,b⟩,rfl⟩ := P.endpoint_surjective v
      obtain ⟨i,j,l,r⟩ := ok e
      cases b
      · exact ⟨i,l⟩
      · exact ⟨j,r⟩
    exact ⟨fun v => (all v).choose,funext fun v => (all v).choose_spec⟩
  have inj : Function.Injective lift :=
    fun _ _ h => funext fun v => f.injective (congrFun h v)
  change ∑ y, T y = _
  rw [← sum_subset (subset_univ (univ.image lift)) (f := T) (by
    intro y _ no
    by_contra hy
    obtain ⟨x,rfl⟩ := hit y hy
    exact no (mem_image_of_mem lift (mem_univ x)))]
  rw [sum_image inj.injOn]
  simp only [T,lift,Function.comp_apply,pad_apply]

end Pattern
end TensorFrontier.Hom
