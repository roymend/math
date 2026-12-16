import TensorFrontier.Transversal

/-! # A connected graph on the rows meeting a fixed column -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

theorem Solid.insert_adj (h : Solid E S) (s : Sym E) (hx : x ∈ S) (e : E x y) :
    Solid E (insert y S) := by
  simpa using (solid_one y).bridge h s (mem_singleton_self _) hx (s e)

namespace Transversal
variable {p : Transversal E m} {i j l o : Fin m}

/-- An edge of the auxiliary graph can be realized inside the column
without meeting any row other than its two endpoints. -/
def Step (p : Transversal E m) (i j : Fin m) :=
  ∃ S, Pack E p.col (p.row i) (p.row j) S ∧
    ∀ ⦃r x⦄, x ∈ S → x ∈ p.row r → r=i ∨ r=j

def Visited (p : Transversal E m) (o : Fin m) (x : V) :=
  ∃ i, Reach p.Step univ o i ∧ ∃ S, S ⊆ p.col ∧ Solid E S ∧ x ∈ S ∧
    (∃ y ∈ S, y ∈ p.row i) ∧ ∀ ⦃r v⦄, v ∈ S → v ∈ p.row r → r=i

theorem visit (h : Reach p.Step univ o i) (c : x ∈ p.col) (r : x ∈ p.row i) :
    p.Visited o x := by
  refine ⟨i,h,{x},singleton_subset_iff.mpr c,solid_one _,mem_singleton_self _,
    ⟨_,mem_singleton_self _,r⟩,?_⟩
  intro j y hy b
  obtain rfl := mem_singleton.mp hy
  exact p.sep b r

theorem visit_step (s : Sym E) (h : p.Visited o x) (cy : y ∈ p.col) (e : E x y) :
    p.Visited o y := by
  obtain ⟨i,t,S,sub,u,hx,⟨z,hz,r⟩,only⟩ := h
  have v := u.insert_adj s hx e
  have l := insert_subset cy sub
  by_cases a : ∃ j, y ∈ p.row j
  · obtain ⟨j,hj⟩ := a
    have step : p.Step i j := by
      refine ⟨insert y S,⟨l,v,⟨z,mem_insert_of_mem hz,r⟩,⟨y,mem_insert_self ..,hj⟩⟩,?_⟩
      intro k b hb bk
      rcases mem_insert.mp hb with rfl|g
      · exact Or.inr (p.sep bk hj)
      · exact Or.inl (only g bk)
    exact visit (t.join (.step (mem_univ _) step (.stay (mem_univ _)))) cy hj
  refine ⟨i,t,_,l,v,mem_insert_self ..,⟨z,mem_insert_of_mem hz,r⟩,?_⟩
  intro k b hb bk
  rcases mem_insert.mp hb with rfl|g
  · exact (a ⟨k,bk⟩).elim
  · exact only g bk

theorem connected_rows (p : Transversal E m) (s : Sym E) (i j) : Reach p.Step univ i j := by
  obtain ⟨x,c,r⟩ := p.meets i
  obtain ⟨y,d,t⟩ := p.meets j
  have u := visit (Reach.stay (mem_univ i)) c r
  obtain ⟨k,l,S,_,_,hy,_,only⟩ :=
    (p.connected c d).closed (Q := p.Visited i) u (fun _ _ h _ cy e => visit_step s h cy e)
  exact (only hy t).symm ▸ l

theorem col_sub (p : Transversal E m) : p.col ⊆ p.zone := subset_union_left

theorem row_sub (p : Transversal E m) (i) : p.row i ⊆ p.zone :=
  fun _ hx => mem.mpr (Or.inr ⟨i,hx⟩)

end Transversal
end TensorFrontier.Route
