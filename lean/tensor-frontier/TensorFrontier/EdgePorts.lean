import TensorFrontier.EdgeSource

/-!
# Numbering incident edges by their order in the list

Only identifiers that actually occur are given slots. The k-th edge at
a vertex receives port k, starting with 0. These slots exhaust the graph.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

namespace Ports

variable {n w D : ℕ} (f : Fin n → Address w)

def order (x : Fin n) :=
  (univ.filter fun i => i < x ∧ f i = f x).card

theorem lower (x : Fin n) : order f x < degree f (f x) := by
  apply Finset.card_lt_card
  constructor
  · exact fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩
  · intro h
    have a := h (show x ∈ univ.filter fun i => f i = f x by simp)
    exact lt_irrefl _ (mem_filter.mp a).2.1

theorem earlier {x y : Fin n} (eq : f x = f y) (lt : x < y) : order f x < order f y := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    obtain ⟨_,lt',ha⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,lt_trans lt' lt,ha.trans eq⟩
  · intro h
    have a := h (show x ∈ univ.filter fun i => i < y ∧ f i = f y by simp [lt,eq])
    exact lt_irrefl _ (mem_filter.mp a).2.1

theorem unique {x y : Fin n} (eq : f x = f y) (h : order f x = order f y) : x = y := by
  rcases lt_trichotomy x y with lt | e | gt
  · exact (ne_of_lt (earlier f eq lt) h).elim
  · exact e
  · exact (ne_of_lt (earlier f eq.symm gt) h.symm).elim

abbrev count := Fintype.card (Set.range f)
def labels := Fintype.equivFin (Set.range f)
def vertex (x : Fin n) := labels f ⟨f x, x, rfl⟩
def name (j : Fin (count f)) := ((labels f).symm j).val

theorem name_vertex (x : Fin n) : name f (vertex f x) = f x := by
  simp [name,vertex]

theorem vertex_eq (x : Fin n) (j : Fin (count f)) :
    vertex f x = j ↔ f x = name f j := by
  rw [vertex,← Equiv.eq_symm_apply]
  exact Subtype.ext_iff

theorem positive (j : Fin (count f)) : 0 < degree f (name f j) := by
  obtain ⟨i,hi⟩ := ((labels f).symm j).property
  exact Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem total : ∑ j, degree f (name f j) = n := by
  have t := Finset.sum_fiberwise univ (vertex f) (fun _ => (1:ℕ))
  simpa [vertex_eq,degree] using t

variable (bound : ∀ a, degree f a ≤ D)

def deg (j : Fin (count f)) : Fin D :=
  ⟨degree f (name f j)-1, by have := positive f j; have := bound (name f j);omega⟩

theorem size (j : Fin (count f)) : (deg f bound j).val + 1 = degree f (name f j) := by
  exact Nat.sub_add_cancel (positive f j)

def arrange (x : Fin n) : Σ j, Fin ((deg f bound j).val + 1) :=
  ⟨vertex f x, order f x, by rw [size, name_vertex];exact lower f x⟩

theorem bijective : Function.Bijective (arrange f bound) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    have e : vertex f x = vertex f y := congrArg Sigma.fst h
    apply unique f
    · rw [← name_vertex f x,← name_vertex f y,e]
    · exact congrArg (fun p : Σ j, Fin ((deg f bound j).val + 1) => p.2.val) h
  · simp only [Fintype.card_fin,Fintype.card_sigma,size]
    exact (total f).symm

def ends : Endpoints D n where
  count := count f
  degree := deg f bound
  slots := Equiv.ofBijective (arrange f bound) (bijective f bound)

end Ports

end TensorFrontier.Cubic.Parity.Projection.EdgeList
