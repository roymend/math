import TensorFrontier.Width

/-!
# Recovering a laminar family of regions from an elimination plan

Each vertex labels the region whose last step removes that vertex.
Incomparable regions are disjoint and have no edge between them.
The boundary of each region fits in the width budget.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

def Below (x y : P.V) (A B : Finset P.V) := A ⊆ B ∧ (y ∉ A ∨ x = y)

def Compare (m : Model) (x y : P.V) (A B : Finset P.V) :=
  Below x y A B ∨ Below y x B A ∨ (m ≠ .abp ∧ Apart A B)

theorem Compare.swap (h : Compare m x y A B) : Compare m y x B A := by
  rcases h with l|r|⟨a,b⟩
  · exact Or.inr (Or.inl l)
  · exact Or.inl r
  · exact Or.inr (Or.inr ⟨a,b.symm⟩)

theorem Apart.smaller (h : Apart A B) (a : U ⊆ A) (b : W ⊆ B) : Apart U W :=
  ⟨Disjoint.mono a b h.1,fun _ hx _ hy => h.2 _ (a hx) _ (b hy)⟩

structure Zones (m : Model) (k : ℕ) (A : Finset P.V) (Z : P.V → Finset P.V) : Prop where
  contain : ∀ ⦃x⦄, x ∈ A → x ∈ Z x
  inside : ∀ ⦃x⦄, x ∈ A → Z x ⊆ A
  size : ∀ ⦃x⦄, x ∈ A → (boundary (Z x)).card ≤ k
  laminar : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → Compare m x y (Z x) (Z y)

theorem Zones.merge {Z W' : P.V → Finset P.V} (a : Zones m k A Z) (b : Zones m k B W')
    (ok : m ≠ .abp) (cut : Apart A B) : ∃ f, Zones m k (A ∪ B) f := by
  let f (x : P.V) := if x ∈ A then Z x else W' x
  have l {x} (hx : x ∈ A) : f x = Z x := ite_eq_left hx
  have r {x} (hx : x ∈ B) : f x = W' x := ite_eq_right (fun h => disjoint_left.mp cut.1 h hx)
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with u|u
    · rw [l u];exact a.contain u
    · rw [r u];exact b.contain u
  · intro x hx
    rcases mem_union.mp hx with u|u
    · rw [l u];exact (a.inside u).trans subset_union_left
    · rw [r u];exact (b.inside u).trans subset_union_right
  · intro x hx
    rcases mem_union.mp hx with u|u
    · rw [l u];exact a.size u
    · rw [r u];exact b.size u
  · intro x hx y hy
    rcases mem_union.mp hx with u|u <;> rcases mem_union.mp hy with v|v
    · rw [l u,l v];exact a.laminar u v
    · rw [l u,r v];exact Or.inr (Or.inr ⟨ok,cut.smaller (a.inside u) (b.inside v)⟩)
    · rw [r u,l v];exact Or.inr (Or.inr ⟨ok,cut.symm.smaller (b.inside u) (a.inside v)⟩)
    · rw [r u,r v];exact b.laminar u v

theorem Zones.top {Z : P.V → Finset P.V} (a : Zones m k A Z) (hn : v ∉ A)
    (hb : (boundary (insert v A)).card ≤ k) : ∃ f, Zones m k (insert v A) f := by
  let f (x : P.V) := if x = v then insert v A else Z x
  have l : f v = insert v A := ite_eq_left rfl
  have r {x} (hx : x ∈ A) : f x = Z x := ite_eq_right (by rintro rfl;contradiction)
  have lt {x} (hx : x ∈ A) : Below x v (Z x) (insert v A) :=
    ⟨(a.inside hx).trans (subset_insert ..),Or.inl (fun h => hn (a.inside hx h))⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|u
    · rw [l];exact mem_insert_self ..
    · rw [r u];exact a.contain u
  · intro x hx
    rcases mem_insert.mp hx with rfl|u
    · rw [l]
    · rw [r u];exact (lt u).1
  · intro x hx
    rcases mem_insert.mp hx with rfl|u
    · rw [l];exact hb
    · rw [r u];exact a.size u
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl|u <;> rcases mem_insert.mp hy with rfl|w
    · exact Or.inl ⟨Subset.rfl,Or.inr rfl⟩
    · rw [l,r w];exact Or.inr (Or.inl (lt w))
    · rw [r u,l];exact Or.inl (lt u)
    · rw [r u,r w];exact a.laminar u w

theorem Plan.zones (p : P.Plan m k A) (ok : m ≠ .formula) : ∃ f, Zones m k A f := by
  induction p with
  | empty => exact ⟨fun _ => ∅,by constructor <;> simp⟩
  | split h _ _ cut _ _ a b => exact a.choose_spec.merge b.choose_spec h cut
  | remove hn _ bd _ a =>
    rw [ite_eq_right ok] at a
    exact a.choose_spec.top hn (bd ok)

end Pattern
end TensorFrontier.Hom
