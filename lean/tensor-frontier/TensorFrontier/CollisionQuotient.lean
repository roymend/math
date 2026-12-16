import TensorFrontier.CloneHost

/-!
# Identifying vertices by collision constraints

Each equality identifies two vertices of one fixed side. A sum over
functions satisfying the equalities is exactly a sum over the quotient.
The coefficient of a system of equalities is its inclusion-exclusion
sign. Multiplicities of quotient graphs need not be simplified.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Merge

variable {A X R : Type}
abbrev PairTest (A : Type) := {p : A × A // p.1 ≠ p.2}
abbrev Tests (A : Type) := Finset (PairTest A)

def rel (D : Tests A) (i j : A) := ∃ h : i ≠ j, (⟨(i,j),h⟩ : PairTest A) ∈ D

variable (D : Tests A)
abbrev Classes := Quot (rel D)
def proj : A → Classes D := Quot.mk _

theorem onto : Function.Surjective (proj D) := by
  intro x
  induction x using Quot.inductionOn with
  | _ i => exact ⟨i,rfl⟩

variable [Fintype A] [Fintype X]

instance classesFinite : Fintype (Classes D) := Fintype.ofSurjective _ (onto D)

def clashes (f : A → X) := univ.filter fun p : PairTest A => f p.val.1 = f p.val.2

omit [Fintype X] in
theorem clashes_empty (f : A → X) : clashes f = ∅ ↔ Function.Injective f := by
  constructor
  · intro h i j e
    by_contra n
    have t : (⟨(i,j),n⟩ : PairTest A) ∈ clashes f := mem_filter.mpr ⟨mem_univ _,e⟩
    simp [h] at t
  · intro h
    exact eq_empty_iff_forall_notMem.mpr fun p hp => p.property (h (mem_filter.mp hp).2)

theorem factor_maps :
    univ.image (fun z : Classes D → X => z ∘ proj D) =
      univ.filter (fun f : A → X => D ⊆ clashes f) := by
  ext f
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨z,rfl⟩ p hp
    exact mem_filter.mpr ⟨mem_univ _,congrArg z (Quot.sound ⟨p.property,hp⟩)⟩
  · intro sub
    have ok : ∀ i j, rel D i j → f i = f j := by
      rintro i j ⟨h,u⟩
      exact (mem_filter.mp (sub u)).2
    exact ⟨Quot.lift f ok,rfl⟩

theorem map_sum_eq [CommRing R] (w : (A → X) → R) :
    (∑ z : Classes D → X, w (z ∘ proj D)) =
      ∑ f : A → X, if D ⊆ clashes f then w f else 0 := by
  have u : Function.Injective (fun z : Classes D → X => z ∘ proj D) := by
    intro a b h
    funext i
    obtain ⟨j,rfl⟩ := onto D i
    exact congrFun h j
  rw [← sum_filter,← factor_maps,sum_image u.injOn]

omit [Fintype X] in
theorem sign_sum [CommRing R] (f : A → X) :
    (∑ D ∈ (clashes f).powerset, (-1 : R)^D.card) =
      if Function.Injective f then 1 else 0 := by
  have t := prod_one_add (f := fun _ : PairTest A => (-1:R)) (clashes f)
  simp only [prod_const] at t
  rw [← t]
  by_cases e : clashes f = ∅
  · simp [e,(clashes_empty f).mp e]
  · simp [mt (clashes_empty f).mpr e,card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)]

theorem sieve [CommRing R] (w : (A → X) → R) :
    (∑ z : A ↪ X, w z) =
      ∑ D : Tests A, (-1:R)^D.card * ∑ v : Classes D → X, w (v ∘ proj D) := by
  have img : univ.image (fun z : A ↪ X => (z : A → X)) =
      univ.filter (fun z : A → X => Function.Injective z) := by
    ext z
    simp only [mem_filter,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨g,t⟩ => t ▸ g.injective,fun h => ⟨⟨z,h⟩,rfl⟩⟩
  have inj : Function.Injective (fun z : A ↪ X => (z : A → X)) :=
    fun _ _ h => Function.Embedding.ext (congrFun h)
  rw [← sum_image (f := w) inj.injOn,img,sum_filter]
  simp only [map_sum_eq,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  have eq : (univ.filter (fun D : Tests A => D ⊆ clashes f)) = (clashes f).powerset := by
    ext; simp
  rw [← sum_filter,eq,← sum_mul,sign_sum]
  split <;> simp

end TensorFrontier.Hom.Inj.Merge
