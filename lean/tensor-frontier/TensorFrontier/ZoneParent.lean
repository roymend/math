import TensorFrontier.Zones

/-! # The nearest enclosing region as a parent -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}
namespace Zones
variable {Z : P.V → Finset P.V} (h : Zones m k univ Z)

def above (Z : P.V → Finset P.V) (x : P.V) :=
  univ.filter fun y => x ∈ Z y ∧ x ≠ y

def best {s : Finset P.V} (u : s.Nonempty) (Z : P.V → Finset P.V) : P.V :=
  (s.exists_min_image (fun y => (Z y).card) u).choose

theorem best_spec {s : Finset P.V} (u : s.Nonempty) (Z : P.V → Finset P.V) :
    best u Z ∈ s ∧ ∀ j ∈ s, (Z (best u Z)).card ≤ (Z j).card :=
  (s.exists_min_image (fun y => (Z y).card) u).choose_spec

def up (Z : P.V → Finset P.V) : Option P.V → Option P.V
  | none => none
  | some x => if u : (above Z x).Nonempty then
      some (best u Z) else none

def rank (Z : P.V → Finset P.V) : Option P.V → ℕ
  | none => 0
  | some x => (Fintype.card P.V + 1) - (Z x).card

def entries (Z : P.V → Finset P.V) : Option P.V → Finset P.V
  | none => ∅
  | some x => insert x (boundary (Z x))

include h
theorem member (x) : x ∈ Z x := h.contain (mem_univ x)
theorem order (x y) : Compare m x y (Z x) (Z y) := h.laminar (mem_univ _) (mem_univ _)

theorem below (hx : x ∈ Z y) : Below x y (Z x) (Z y) := by
  rcases h.order x y with l|⟨_,ne|e⟩|⟨_,cut⟩
  · exact l
  · contradiction
  · subst y; exact ⟨Subset.rfl,Or.inr rfl⟩
  · exact (disjoint_left.mp cut.1 (h.member _) hx).elim

theorem smaller (hx : x ∈ Z y) (ne : x ≠ y) : Z x ⊂ Z y := by
  obtain ⟨sub,dis⟩ := h.below hx
  exact ⟨sub,fun rev => (dis.resolve_right ne) (rev (h.member _))⟩

theorem nested {w : P.V} (hx : w ∈ Z x) (hy : w ∈ Z y) (le : (Z x).card ≤ (Z y).card) :
    x ∈ Z y := by
  rcases h.order x y with l|r|⟨_,cut⟩
  · exact l.1 (h.member _)
  · rw [eq_of_subset_of_card_le r.1 le]
    exact h.member _
  · exact (disjoint_left.mp cut.1 hx hy).elim

theorem enclose (hy : y ∈ boundary (Z x)) : x ∈ Z y := by
  obtain ⟨no,w,hw,adj⟩ := boundary_iff.mp hy
  rcases h.order x y with l|r|⟨_,cut⟩
  · exact l.1 (h.member _)
  · exact (no (r.1 (h.member _))).elim
  · exact (cut.2 w hw y (h.member _) adj.symm).elim

theorem step (hx : x ∈ Z y) (ne : x ≠ y) :
    ∃ v, up Z (some x) = some v ∧ Z x ⊂ Z v ∧ v ∈ Z y := by
  have a : y ∈ above Z x := mem_filter.mpr ⟨mem_univ _,hx,ne⟩
  have u : (above Z x).Nonempty := ⟨y,a⟩
  let f := best u Z
  have hf : f ∈ above Z x ∧ ∀ j ∈ above Z x, (Z f).card ≤ (Z j).card := best_spec u Z
  obtain ⟨l,r⟩ := (mem_filter.mp hf.1).2
  exact ⟨f,by rw [up,dite_eq_left u],h.smaller l r,h.nested l hx (hf.2 _ a)⟩

theorem decreases (i : Option P.V) (hi : i ≠ none) : rank Z (up Z i) < rank Z i := by
  obtain ⟨x,rfl⟩ := Option.ne_none_iff_exists'.mp hi
  have cx : (Z x).card ≤ Fintype.card P.V := card_le_univ _
  rw [up]
  split
  · next u =>
    let f := best u Z
    have hf : f ∈ above Z x := (best_spec u Z).1
    obtain ⟨l,r⟩ := (mem_filter.mp hf).2
    have small := card_lt_card (h.smaller l r)
    change Fintype.card P.V + 1 - (Z f).card < Fintype.card P.V + 1 - (Z x).card
    omega
  · change 0 < Fintype.card P.V + 1 - (Z x).card; omega

end Zones
end Pattern
end TensorFrontier.Hom
