import PrimeBounds.Variation

/-! # Collecting all uses of each cubic product before expanding it -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]


variable {V A B : Type} [AddCommGroup V] [Module F V] [Fintype A] [Fintype B]

/-- Linear combinations in a fixed finite list. -/
def combos (f : A → V → F) : Submodule F (V → F) where
  carrier := {q | ∃ c : A → F, ∀ x, q x = ∑ i, c i * f i x}
  zero_mem' := ⟨0,fun x => by simp⟩
  add_mem' := by
    rintro p q ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun x => by simp [ha,hb,add_mul,Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro r p ⟨a,h⟩
    exact ⟨r • a,fun x => by simp [h,Finset.mul_sum,mul_assoc]⟩

omit [AddCommGroup V] [Module F V] in
theorem gen (f : A → V → F) (i : A) : f i ∈ combos f := by
  exact ⟨fun j => if j = i then 1 else 0,by intro x; simp [ite_mul]⟩

/-- The two-by-two products have scalar coefficients. The one-by-three
products have one linear multiplier per cubic label. -/
def collected (f : A → V → F) (g : B → V → F) : Submodule F (V → F) where
  carrier := {q | ∃ (d : A → A → F) (l : B → V →ₗ[F] F), ∀ x, q x =
    (∑ i, ∑ j, d i j * f i x * f j x) + ∑ i, l i x * g i x}
  zero_mem' := ⟨0,0,fun x => by simp⟩
  add_mem' := by
    rintro p q ⟨d,l,he⟩ ⟨m,n,hf⟩
    refine ⟨d+m,l+n,fun x => ?_⟩
    simp only [Pi.add_apply,LinearMap.add_apply,he,hf,add_mul,Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro a p ⟨d,l,he⟩
    refine ⟨a • d,a • l,fun x => ?_⟩
    simp [he,mul_add,Finset.mul_sum,mul_assoc]

variable {f : A → V → F} {g : B → V → F} {p q : V → F}

theorem two_two (hp : p ∈ combos f) (hq : q ∈ combos f) :
    p*q ∈ collected f g := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  refine ⟨fun i j => a j * b i,0,fun x => ?_⟩
  simp [ha,hb,Finset.mul_sum,mul_left_comm,mul_comm]

theorem one_three (l : V →ₗ[F] F) (hq : q ∈ combos g) :
    (l : V → F)*q ∈ collected f g := by
  obtain ⟨a,ha⟩ := hq
  refine ⟨0,fun i => a i • l, fun x => ?_⟩
  simp [ha,Finset.mul_sum,mul_assoc,mul_comm]

end Circuit
end PrimeBounds
