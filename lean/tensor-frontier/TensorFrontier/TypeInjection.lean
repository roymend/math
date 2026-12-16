import TensorFrontier.InjectionLabels
import TensorFrontier.TypeSamples

/-! # A product formula for the sum over injections of vertices of finitely many types -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Cover
open MvPolynomial
variable {A X T R F σ : Type} [Fintype A] [Fintype X] [Fintype T]
  [CommSemiring R] [Field F]

def blank (W : X → T → R) (i : X) : Option T → R
  | none => 1
  | some b => W i b

def placement (t : A → T) (W : X → T → R) :=
  ∑ z : A ↪ X, ∏ a : A, W (z a) (t a)

omit [Fintype T] in
theorem by_tag (t : A → T) (W : X → T → R) (z : A ↪ X) :
    (∏ a, W (z a) (t a)) = ∏ i, blank W i (tag t z i) := by
  have e := prod_subset (f := fun i => blank W i (tag t z i))
    (subset_univ (univ.image z)) (by
      intro i _ hi
      have h : i ∉ Set.range z := fun ⟨j,p⟩ => hi (mem_image.mpr ⟨j,mem_univ _,p⟩)
      simp [tag,h,blank])
  rw [← e,prod_image z.injective.injOn]
  exact prod_congr rfl fun i _ => by rw [tag_at,blank]

theorem place_count (t : A → T) (W : X → T → R) (z : A ↪ X) :
    placement t W = (∑ x : X → Option T,
      if tally x = tally (tag t z) then ∏ i, blank W i (x i) else 0) *
      (Fintype.card (fiber t (tag t z)) : R) := by
  unfold placement
  simp_rw [by_tag t W]
  rw [← Fintype.sum_fiberwise (tag t) (fun z : A ↪ X => ∏ i, blank W i (tag t z i)),sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have e (w : fiber t x) : (∏ i, blank W i (tag t w.val i)) = ∏ i, blank W i (x i) := by
    rw [w.property]
  simp_rw [e]
  rw [sum_const,card_univ,nsmul_eq_mul,fiber_card t z x]
  split <;> simp [mul_comm]

theorem place_grid [Infinite F] (t : A → T) (W : X → T → MvPolynomial σ F) (z : A ↪ X) :
    ∃ (y : Grid (Option T) (Fintype.card X) → Option T → F)
      (a : Grid (Option T) (Fintype.card X) → F),
      placement t W = ∑ u, layer (blank W) (y u) * C (a u) := by
  obtain ⟨y,a,h⟩ := interpolate (blank W) (tally (tag t z))
  let r := Fintype.card (fiber t (tag t z))
  refine ⟨y,fun u => a u * (r : F),?_⟩
  rw [place_count t W z,h,sum_mul]
  apply sum_congr
  · ext; simp
  intro u _
  rw [map_mul,map_natCast,mul_assoc]

end TensorFrontier.Hom.Inj.Cover
