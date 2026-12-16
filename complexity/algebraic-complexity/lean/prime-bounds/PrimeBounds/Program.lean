import Mathlib.Tactic

/-! # Rational arithmetic programs with free linear combinations

A state is a set of named values in a field. A step inserts a value and
keeps the whole earlier set. The finite list of operations is existential,
so state equality does not give a circuit any test or branch.
-/

noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]


inductive Run (C S : Set F) : ℕ → Set F → Prop where
  | start : Run C S 0 S
  | lin {n T a x y} : Run C S n T → a ∈ C → x ∈ T → y ∈ T → Run C S n (insert (x+a*y) T)
  | mul {n T x y} : Run C S n T → x ∈ T → y ∈ T → Run C S (n+1) (insert (x*y) T)
  | div {n T x y} : Run C S n T → x ∈ T → y ∈ T → y ≠ 0 → Run C S (n+1) (insert (x/y) T)

variable {C S T : Set F} {n : ℕ}

/-- A charged operation is recorded as the two factors of a product
identity. For a quotient one of these is the newly computed value. -/
def Recipes (C S T : Set F) (G : Finset (F × F)) : Prop :=
  ∀ (p : F → Prop), (∀ x ∈ S, p x) →
    (∀ a ∈ C, ∀ x y, p x → p y → p (x+a*y)) →
    (∀ x y, (x,y) ∈ G → p x → p y → p (x*y)) →
    (∀ x y, (x/y,y) ∈ G → y ≠ 0 → p x → p y → p (x/y)) →
    ∀ x ∈ T, p x

theorem Run.subset (h : Run C S n T) : S ⊆ T := by
  induction h with
  | start => exact Set.Subset.rfl
  | lin _ _ _ _ ih | div _ _ _ _ ih => exact ih.trans (Set.subset_insert ..)
  | mul _ _ _ ih => exact ih.trans (Set.subset_insert ..)

theorem Run.recipes (h : Run C S n T) :
    ∃ G : Finset (F × F), G.card ≤ n ∧ (∀ g ∈ G, g.1 ∈ T ∧ g.2 ∈ T) ∧ Recipes C S T G := by
  induction h with
  | start => exact ⟨∅,by simp,by simp,fun _ h _ _ _ => h⟩
  | @lin n T a x y _ ha hx hy ih =>
    obtain ⟨G,hg,hw,he⟩ := ih
    refine ⟨G,hg,fun g h => ⟨.inr (hw _ h).1,.inr (hw _ h).2⟩,?_⟩
    intro p h l m d
    have f := he p h l m d
    rintro t (rfl|ht)
    · exact l _ ha _ _ (f _ hx) (f _ hy)
    · exact f _ ht
  | @mul n T x y _ hx hy ih =>
    obtain ⟨G,hg,hw,he⟩ := ih
    refine ⟨insert (x,y) G,(Finset.card_insert_le ..).trans (Nat.succ_le_succ hg),?_,?_⟩
    · intro g h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨.inr hx,.inr hy⟩
      · exact ⟨.inr (hw _ h).1,.inr (hw _ h).2⟩
    intro p h l m d
    have f := he p h l (fun a b e => m a b (Finset.mem_insert_of_mem e))
      (fun a b e => d a b (Finset.mem_insert_of_mem e))
    rintro t (rfl|ht)
    · exact m _ _ (Finset.mem_insert_self ..) (f _ hx) (f _ hy)
    · exact f _ ht
  | @div n T x y _ hx hy hn ih =>
    obtain ⟨G,hg,hw,he⟩ := ih
    refine ⟨insert (x/y,y) G,(Finset.card_insert_le ..).trans (Nat.succ_le_succ hg),?_,?_⟩
    · intro g h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨.inl rfl,.inr hy⟩
      · exact ⟨.inr (hw _ h).1,.inr (hw _ h).2⟩
    intro p h l m d
    have f := he p h l (fun a b e => m a b (Finset.mem_insert_of_mem e))
      (fun a b e => d a b (Finset.mem_insert_of_mem e))
    rintro t (rfl|ht)
    · exact d _ _ (Finset.mem_insert_self ..) hn (f _ hx) (f _ hy)
    · exact f _ ht

end Circuit
end PrimeBounds
