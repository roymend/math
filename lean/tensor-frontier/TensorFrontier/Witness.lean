import TensorFrontier.StateLower
import TensorFrontier.SplitGrid
import TensorFrontier.Schema

/-! # Fixed subcubic witnesses for the three models -/
noncomputable section
open OAI OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.State
open IncidenceGraph CircuitSlot

theorem grid {F : Type} [Field F] (eu : EuclideanInput F) (k : ℕ) :
    ∃ n, 1 ≤ n ∧ Hard F .circuit (Split.graph n) k := by
  let b := (k+3)^2
  let n := 3*b
  let G := Split.graph n
  have hb : 0 < b := by dsimp [b]; positivity
  have hn : 0 < n := by dsimp [n]; omega
  have : Nonempty G.E := ⟨.inl (⟨0,hn⟩,⟨0,hn⟩)⟩
  have hd : 2 ≤ Fintype.card G.V := by
    rw [show Fintype.card G.V = _ from Split.order n]
    nlinarith
  refine ⟨n, hn, circuit eu G b k hd ?_ ?_⟩
  · intro U hU
    obtain ⟨lo,hi⟩ := (mem_balancedFamily U).mp hU
    have hc := card_add_card_compl U
    have ord : Fintype.card G.V = n*(n*2) := Split.order n
    have h : n ≤ 3*(G.boundaryEdges U).card :=
      Split.balanced U hn (by omega) (by omega)
    dsimp only [n] at h
    omega
  · dsimp [b]
    push_cast
    rw [Real.sqrt_sq (by positivity)]
    linarith

inductive Family : Model → IncidenceGraph → Prop
  | grid (n : ℕ) (hn : 1 ≤ n) : Family .circuit (Split.graph n)
  | tree (j : ℕ) (hj : 1 ≤ j) : Family .abp (BinaryTree.graph j)
  | path (d : ℕ) (hd : 2 ≤ d) : Family .formula (IncidenceGraph.path d)

private theorem parent_edge (h : ℕ) (u : BinaryTree.V h) (hu : u ≠ BinaryTree.root h) :
    ∃ e, OAI.Hierarchy.BinaryTree.right h e = u := by
  induction h with
  | zero =>
    exact (hu (Subsingleton.elim (α := Unit) _ _)).elim
  | succ h ih =>
    change Option (Bool × BinaryTree.V h) at u
    cases u with
    | none => exact (hu rfl).elim
    | some p =>
      obtain ⟨b,v⟩ := p
      by_cases hv : v = BinaryTree.root h
      · subst v
        exact ⟨BinaryTree.rootEdge b,rfl⟩
      obtain ⟨e, rfl⟩ := ih v hv
      exact ⟨BinaryTree.childEdge b e,rfl⟩

theorem Family.regular {m : Model} {G : IncidenceGraph} (h : Family m G) : Regular G := by
  cases h with
  | grid n hn =>
    exact ⟨⟨.inl (⟨0,hn⟩,⟨0,hn⟩)⟩,Split.occupied,Split.degree⟩
  | tree j hj =>
    cases j with
    | zero => omega
    | succ h =>
      refine ⟨⟨.inl false⟩,?_,BinaryTree.degree_le_three _⟩
      intro v
      by_cases hv : v = BinaryTree.root (h+1)
      · exact ⟨⟨.inl false,Or.inl hv.symm⟩⟩
      obtain ⟨e, he⟩ := parent_edge _ v hv
      exact ⟨⟨e,Or.inr he⟩⟩
  | path d hd =>
    refine ⟨⟨⟨0,by omega⟩⟩,?_,fun v => (path_degree_le d v).trans (by decide)⟩
    rintro ⟨i,hi⟩
    cases i with
    | zero => exact ⟨⟨⟨0,by omega⟩,Or.inl rfl⟩⟩
    | succ k => exact ⟨⟨⟨k,by omega⟩,Or.inr rfl⟩⟩

/-- Fixed witnesses work uniformly for all full-support choices of
coefficients, even if the coefficients depend on the alphabet. -/
theorem witnesses {F : Type} [Field F] (eu : EuclideanInput F) (m : Model) (k : ℕ) :
    ∃ G, Family m G ∧ Hard F m G k := by
  cases m with
  | formula =>
    obtain ⟨d,hd,h⟩ := path eu k
    exact ⟨_,.path d hd,h⟩
  | abp =>
    obtain ⟨j,hj,h⟩ := tree eu k
    exact ⟨_,.tree j hj,h⟩
  | circuit =>
    obtain ⟨n,hn,h⟩ := grid eu k
    exact ⟨_,.grid n hn,h⟩

end TensorFrontier.State
