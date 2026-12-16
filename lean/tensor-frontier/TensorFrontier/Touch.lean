import TensorFrontier.Roles

/-! # Counting undirected incidences of selected edge occurrences -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

abbrev Lend (P : Pattern) (e : P.E) : P.V := .inl (P.left e)
abbrev Rend (P : Pattern) (e : P.E) : P.V := .inr (P.right e)

def Touch (P : Pattern) (e : P.E) (v : P.V) : Prop :=
  P.Lend e = v ∨ P.Rend e = v

def Between (P : Pattern) (e : P.E) (x y : P.V) : Prop :=
  (P.Lend e = x ∧ P.Rend e = y) ∨ (P.Lend e = y ∧ P.Rend e = x)

def Adj (P : Pattern) (x y : P.V) := ∃ e, P.Between e x y

variable {e : P.E} {x y z : P.V}

theorem Between.symm (h : P.Between e x y) : P.Between e y x := Or.symm h

theorem Between.ne (h : P.Between e x y) : x ≠ y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Lend,Rend]

theorem Between.ends (h : P.Between e x y) : P.Touch e z ↔ x=z ∨ y=z := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact or_comm

theorem Adj.symm (h : P.Adj x y) : P.Adj y x := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

theorem Adj.ne (h : P.Adj x y) : x ≠ y := by
  obtain ⟨e,he⟩ := h
  exact he.ne

def hits (P : Pattern) (L : Finset P.E) (v : P.V) :=
  ∑ e ∈ L, if P.Touch e v then 1 else 0

theorem hits_pos {L : Finset P.E} : 0 < P.hits L x ↔ ∃ e ∈ L, P.Touch e x := by
  rw [hits,← card_filter,card_pos,filter_nonempty_iff]

theorem hit_of {L : Finset P.E} (h : e ∈ L) :
    0 < P.hits L (P.Lend e) ∧ 0 < P.hits L (P.Rend e) :=
  ⟨hits_pos.mpr ⟨e,h,Or.inl rfl⟩,hits_pos.mpr ⟨e,h,Or.inr rfl⟩⟩

@[simp] theorem hits_empty (P : Pattern) (x : P.V) : P.hits ∅ x = 0 := sum_empty

theorem hits_union {L R : Finset P.E} (hd : Disjoint L R) (v : P.V) :
    P.hits (L ∪ R) v = P.hits L v + P.hits R v :=
  sum_union hd

theorem Between.hits (h : P.Between e x y) (v : P.V) :
    P.hits {e} v = (if x=v then 1 else 0) + (if y=v then 1 else 0) := by
  rw [Pattern.hits,sum_singleton]
  by_cases l : x = v
  · subst v
    simp [h.ends,h.ne.symm]
  · simp [h.ends,l]

theorem total_left (L : Finset P.E) : ∑ x, P.hits L (.inl x) = L.card := by
  unfold hits
  rw [sum_comm]
  simp [Touch,Lend,Rend]

theorem total_right (L : Finset P.E) : ∑ y, P.hits L (.inr y) = L.card := by
  unfold hits
  rw [sum_comm]
  simp [Touch,Lend,Rend]

end Pattern
end TensorFrontier.Hom
