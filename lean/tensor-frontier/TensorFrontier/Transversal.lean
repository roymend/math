import TensorFrontier.Slices

/-! # Localizing an ordered crossing to disjoint columns -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

structure Transversal (E : V → V → Prop) (m : ℕ) where
  col : Finset V
  row : Fin m → Finset V
  connected : Solid E col
  solid : ∀ r, Solid E (row r)
  meets : ∀ r, ∃ x ∈ col, x ∈ row r
  sep : ∀ ⦃r s x⦄, x ∈ row r → x ∈ row s → r=s

def Transversal.zone (p : Transversal E m) := p.col ∪ univ.biUnion p.row

theorem Transversal.mem {p : Transversal E m} :
    x ∈ p.zone ↔ x ∈ p.col ∨ ∃ i, x ∈ p.row i := by simp [zone]

structure Aligned (c : Crossing E m d) extends Slices c.rows d where
  correct : ∀ r t, t ≤ (c.rows.row r).len → ∀ j, (c.rows.row r).node t ∈ c.cols.bag j →
    label r t = j

theorem Crossing.align (c : Crossing E m d) (pos : 0 < d) : Nonempty (Aligned c) := by
  let P (r : Fin m) (j) (t) :=
    t ≤ (c.rows.row r).len ∧ (c.rows.row r).node t ∈ c.cols.bag j
  have ord (r) (i j) (lt : i < j) (a b) (ha : P r i a) (hb : P r j b) : a < b :=
    c.order i j lt r a ha.1 ha.2 b hb.1 hb.2
  choose f mono correct using fun r => interpolate pos (P r) (ord r)
  refine ⟨⟨⟨f,mono,?_⟩,fun r t ht j e => correct r j t ⟨ht,e⟩⟩⟩
  intro r j
  obtain ⟨t,ht,hit⟩ := c.meets r j
  exact ⟨t,ht,correct r j t ⟨ht,hit⟩⟩

namespace Aligned
variable {c : Crossing E m d} (a : Aligned c) (s : Sym E)
  {i j : Fin d} {p q : Fin m}

def column (a : Aligned c) (s : Sym E) (j : Fin d) : Transversal E m where
  col := c.cols.bag j
  row r := a.part r j
  connected := c.cols.solid _
  solid r := a.solid s r j
  meets r := by
    obtain ⟨t,ht,hit⟩ := c.meets r j
    exact ⟨_,hit,a.mem.mpr ⟨t,ht,a.correct r t ht j hit,rfl⟩⟩
  sep _ _ _ l r := (a.sep l r).1

theorem slot (hx : x ∈ a.part p i) (h : x ∈ c.cols.bag j) : i = j := by
  obtain ⟨t,ht,e,rfl⟩ := a.mem.mp hx
  exact e.symm.trans (a.correct p t ht j h)

theorem disjoint (hi : x ∈ (a.column s i).zone) (hj : x ∈ (a.column s j).zone) :
    i = j := by
  rcases Transversal.mem.mp hi with l|⟨p,l⟩ <;> rcases Transversal.mem.mp hj with r|⟨q,r⟩
  · exact c.cols.sep l r
  · exact (a.slot (p := q) (i := j) r l).symm
  · exact a.slot (p := p) (i := i) l r
  · exact (a.sep (p := p) (q := q) (i := i) (j := j) l r).2

end Aligned
end TensorFrontier.Route
