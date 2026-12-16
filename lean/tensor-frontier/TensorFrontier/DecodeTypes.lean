import TensorFrontier.ExteriorTypes

/-!
# Recognizing the types after an exterior match

The original and new matrices coincide outside the active rows and
columns. The induced map on exterior row types is a permutation. It
preserves the large types. All small occurrences are used outside the
active block, so every active row decodes to a large exterior type.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

private theorem reflect {Z : Type} [Finite Z] (P : Z → Prop) (f : Z → Z)
    (i : Function.Injective f) (h : ∀ z, P z → P (f z)) {z} (p : P (f z)) : P z := by
  let g : {x // P x} → {x // P x} := fun x => ⟨f x.val,h x.val x.property⟩
  have j : Function.Injective g := fun _ _ e => Subtype.ext (i (congrArg Subtype.val e))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective j ⟨_,p⟩
  have eq : x.val = z := i (congrArg Subtype.val hx)
  exact eq ▸ x.property

namespace Side
variable {X Y : Type} [Fintype X] {M : X → Y → Bool} {k q : ℕ}
  (A : Side M k q) (p : Equiv.Perm X)

def Distinct := ∀ x, A.Out x → ∀ y, A.Out y → M (p x) = M (p y) → M x = M y

variable {A p}

theorem decode_types (h : A.Distinct p) :
    (∀ x, ∃ y, A.Out y ∧ M (p y) = M (p x)) ∧
    (∀ x, A.Out x → ∀ y, A.Out y → M x = M y → M (p x) = M (p y)) := by
  have exists_rep (t : ↥(types M)) : ∃ x, A.Out x ∧ M x = t.val := by
    obtain ⟨x,_,a⟩ := mem_image.mp t.property
    obtain ⟨y,b,c⟩ := A.exterior x
    exact ⟨y,b,c.trans a⟩
  choose rep ext val using exists_rep
  let ty : X → ↥(types M) := fun x => ⟨M x,mem_image_of_mem M (mem_univ x)⟩
  let f : ↥(types M) → ↥(types M) := fun t => ty (p (rep t))
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    rw [← val a,← val b]
    exact h _ (ext a) _ (ext b) (congrArg Subtype.val e)
  have aux (x) : ∃ t, M (p (rep t)) = M (p x) := by
    obtain ⟨t,eq⟩ := Finite.surjective_of_injective inj (ty (p x))
    exact ⟨t,congrArg Subtype.val eq⟩
  constructor
  · intro x
    obtain ⟨t,eq⟩ := aux x
    exact ⟨_,ext t,eq⟩
  intro x hx y hy e
  obtain ⟨a,u⟩ := aux x
  obtain ⟨b,v⟩ := aux y
  have eq : a = b := by
    apply Subtype.ext
    rw [← val a,← val b,h _ (ext a) _ hx u,h _ (ext b) _ hy v,e]
  exact u.symm.trans (eq ▸ v : M (p (rep a)) = _)

theorem carries_large (h : A.Distinct p) {x} (s : A.Out x)
    (big : A.cutoff ≤ mass M x) : A.cutoff ≤ mass M (p x) := by
  have sub : (A.rest x).image p ⊆ univ.filter (fun z => M z = M (p x)) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_sdiff.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(decode_types h).2 _ v _ s (mem_filter.mp u).2⟩
  have l := card_le_card sub
  rw [card_image_of_injective _ p.injective] at l
  exact (A.many big).le.trans l

theorem reflects_large (h : A.Distinct p) {x} (s : A.Out x)
    (big : A.cutoff ≤ mass M (p x)) : A.cutoff ≤ mass M x := by
  let ty : X → ↥(types M) := fun x => ⟨M x,mem_image_of_mem M (mem_univ x)⟩
  have exists_rep (t : ↥(types M)) : ∃ x, A.Out x ∧ M x = t.val := by
    obtain ⟨x,_,a⟩ := mem_image.mp t.property
    obtain ⟨y,b,c⟩ := A.exterior x
    exact ⟨y,b,c.trans a⟩
  choose rep ext val using exists_rep
  let f : ↥(types M) → ↥(types M) := fun t => ty (p (rep t))
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    rw [← val a,← val b]
    exact h _ (ext a) _ (ext b) (congrArg Subtype.val e)
  let good (t : ↥(types M)) := A.cutoff ≤ howMany M t.val
  have forward (t) (g : good t) : good (f t) := by
    apply carries_large h (ext t)
    rw [mass,val]
    exact g
  apply reflect good f inj forward (z := ty x)
  change A.cutoff ≤ mass M (p (rep (ty x)))
  rw [mass_eq M ((decode_types h).2 _ (ext (ty x)) _ s (val _))]
  exact big

theorem decode_large (h : A.Distinct p) {x : X} (s : x ∈ A.active) :
    ∃ y, A.Out y ∧ M (p y) = M (p x) ∧ A.cutoff ≤ mass M y := by
  obtain ⟨y,t,u⟩ := (decode_types h).1 x
  refine ⟨y,t,u,reflects_large h t ?_⟩
  rw [mass_eq M u]
  have forward (z) (l : ¬ A.cutoff ≤ mass M z) : ¬ A.cutoff ≤ mass M (p z) := by
    have out : A.Out z := fun i => l (A.active_large i)
    exact fun a => l (reflects_large h out a)
  by_contra no
  exact reflect _ p p.injective forward no (A.active_large s)

end Side

end TensorFrontier.Hom.Inj.Saturated
