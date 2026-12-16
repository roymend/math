import TensorFrontier.RectClassification

/-!
# A square block of ones padded by zero rows and columns

A t by t complete bipartite graph has two row types after
padding. Its deletion number is t if both dimensions are at
least 2t. Pinning the active vertices on the smaller side yields
a cheap symmetric circuit whenever that side to the power t is
at most the combined dimension.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open Inj.Cover Inj.Saturated
namespace Biclique
variable {n m t b : ℕ}

def firstPart (n t : ℕ) := univ.filter (fun i : Fin n => i.val < t)

theorem count (a : t ≤ n) : (firstPart n t).card = t := by
  let j := Fin.castLEEmb a
  have e : firstPart n t = univ.image j := by
    ext i
    simp only [firstPart,mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun h => ⟨⟨i.val,h⟩,rfl⟩,by rintro ⟨x,rfl⟩;exact x.isLt⟩
  rw [e,card_image_of_injective _ j.injective,card_univ,Fintype.card_fin]

def block (n m t : ℕ) (i : Fin n) (j : Fin m) := decide (i.val < t ∧ j.val < t)

theorem opposite : Function.swap (block n m t) = block m n t := by
  funext i j
  simp [block,Function.swap,and_comm]

theorem two : (types (block n m t)).card ≤ 2 := by
  let f (a : Bool) (j : Fin m) := decide (a = true ∧ j.val < t)
  have e : types (block n m t) ⊆ univ.image f := by
    intro g hg
    obtain ⟨i,rfl⟩ := (mem_types _ _).mp hg
    exact mem_image.mpr ⟨decide (i.val < t),mem_univ _,by funext j;simp [block,f]⟩
  exact (card_le_card e).trans (card_image_le.trans (by simp))

theorem survivor {U : Finset (Fin n)} (h : 2*t ≤ n) (a : U.card < t) :
    (∃ i ∉ U, i.val < t) ∧ (∃ j ∉ U, t ≤ j.val) := by
  have c := count (t := t) (n := n) (by omega)
  constructor
  · by_contra! e
    have sub : firstPart n t ⊆ U := by
      intro i hi
      exact of_not_not fun u => (not_lt_of_ge (e i u)) (mem_filter.mp hi).2
    have := card_le_card sub
    omega
  by_contra! e
  have sub : (firstPart n t)ᶜ ⊆ U := by
    intro i hi
    exact of_not_not fun u => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,e i u⟩)
  have l := card_le_card sub
  rw [card_compl,Fintype.card_fin] at l
  omega

theorem deletion (a : 2*t ≤ n) (c : 2*t ≤ m) :
    Thin (block n m t) b ↔ t ≤ b := by
  constructor
  · rintro ⟨U,V,d,h⟩
    by_contra! e
    obtain ⟨⟨i,u,hi⟩,⟨j,v,hj⟩⟩ := survivor (U := U) a (by omega)
    obtain ⟨⟨x,p,hx⟩,⟨y,q,hy⟩⟩ := survivor (U := V) c (by omega)
    rcases h with h|h
    · have := h i u x p y q
      simp [block,hi,hx,not_lt.mpr hy] at this
    have := h x p i u j v
    simp [Function.swap,block,hi,hx,not_lt.mpr hj] at this
  intro l
  refine ⟨firstPart n t,∅,by rw [count (by omega),card_empty];omega,.inl ?_⟩
  intro i hi j _ k _
  simp [firstPart] at hi
  simp [block,not_lt.mpr hi]

theorem row (t : ℕ) (a : t ≤ n) (e : n^t ≤ b) (q : 1 ≤ b) :
    RowOnly (block n m t) (firstPart n t) ∅ ∧
      Wired.Counts (block n m t) (firstPart n t) ∅ 2 b := by
  refine ⟨?_,(card_le_univ _).trans ?_,?_,(injections _).trans ?_,(injections _).trans ?_⟩
  · intro i hi j _ k _
    simp [firstPart] at hi
    simp [block,not_lt.mpr hi]
  · simp
  · let f (v : Bool) := univ.filter
      (fun i : ↥(firstPart n t) => i.val.val < t ∧ v = true)
    have sub : univ.image (neighbors (Function.swap (block n m t)) ∅ (firstPart n t)) ⊆
        univ.image f := by
      intro u hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      refine mem_image.mpr ⟨decide (j.val.val < t),mem_univ _,?_⟩
      ext i
      simp [f,neighbors,block,Function.swap]
    have bd : (univ.image f).card ≤ 2 := card_image_le.trans (by simp)
    have z := (card_le_card sub).trans bd
    convert z using 4
  · simpa [count a] using e
  simpa using q

theorem cheap (a : t ≤ min n m) (h : (min n m)^t ≤ n+m+1) :
    Feasible (block n m t) 2 (n+m+1) := by
  rcases le_total n m with e|e
  · rw [min_eq_left e] at a h
    exact ⟨_,_,.inl (row t a h (by omega))⟩
  rw [min_eq_right e] at a h
  exact ⟨∅,firstPart m t,.inr (by rw [opposite];exact row t a h (by omega))⟩

end Biclique

end TensorFrontier.Hom.Rectangular
