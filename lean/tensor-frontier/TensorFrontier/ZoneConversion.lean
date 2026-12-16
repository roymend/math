import TensorFrontier.ZoneParent

/-! # From elimination plans to rooted tree and path decompositions -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}
namespace Zones

private theorem climb {I : Type} (p : I → I) (l : I → ℕ) (H : I → Prop) (u : I)
    (step : ∀ i, H i → i ≠ u → H (p i) ∧ l (p i) < l i)
    (x : I) (hx : H x) : ∃ n, p^[n] x = u ∧ ∀ j ≤ n, H (p^[j] x) := by
  induction x using WellFounded.induction (measure l).wf with
  | h x ih =>
    by_cases e : x = u
    · exact ⟨0,e,by simpa⟩
    obtain ⟨h1,h2⟩ := step x hx e
    obtain ⟨n,hn,h⟩ := ih (p x) h2 h1
    refine ⟨n+1,by rwa [Function.iterate_succ_apply],?_⟩
    rintro (_|j) hj
    · exact hx
    · rw [Function.iterate_succ_apply]
      exact h j (by omega)

variable {Z : P.V → Finset P.V} (h : Zones m k univ Z)
include h

theorem running (v : P.V) (i : Option P.V) (hi : v ∈ entries Z i) :
    ∃ n, (up Z)^[n] i = some v ∧ ∀ j ≤ n, v ∈ entries Z ((up Z)^[j] i) := by
  apply climb (up Z) (rank Z) (fun t => v ∈ entries Z t) (some v) _ i hi
  rintro (_|x) hx ne
  · exact (notMem_empty v hx).elim
  have nv : x ≠ v := fun e => ne (congrArg some e)
  obtain ⟨no,w,hw,adj⟩ := boundary_iff.mp ((mem_insert.mp hx).resolve_left (Ne.symm nv))
  have hxv := h.enclose (boundary_iff.mpr ⟨no,w,hw,adj⟩)
  obtain ⟨y,hy,sub,hyv⟩ := h.step hxv nv
  refine ⟨?_,h.decreases _ (by simp)⟩
  rw [hy,entries]
  rcases (h.below hyv).2 with l|r
  · exact mem_insert_of_mem (boundary_iff.mpr ⟨l,w,sub.1 hw,adj⟩)
  · exact mem_insert.mpr (Or.inl r.symm)

theorem together (e : P.Adj x y) : ∃ t, x ∈ entries Z t ∧ y ∈ entries Z t := by
  by_cases hy : y ∈ Z x
  · have hn := ((h.below hy).2.resolve_right e.ne.symm)
    exact ⟨some y,mem_insert_of_mem (boundary_iff.mpr ⟨hn,y,h.member y,e⟩),mem_insert_self ..⟩
  exact ⟨some x,mem_insert_self ..,
    mem_insert_of_mem (boundary_iff.mpr ⟨hy,x,h.member x,e.symm⟩)⟩


omit h in
theorem here (Z : P.V → Finset P.V) (v : P.V) : v ∈ entries Z (some v) := mem_insert_self ..

def decomp (h : Zones m k univ Z) : P.Bags where
  Bag := Option P.V
  root := none
  parent := up Z
  level := rank Z
  parent_root := rfl
  parent_lt := h.decreases
  bag := entries Z
  vertex_cover v := ⟨some v,here Z v⟩
  edge_cover e := h.together (x := P.Lend e) (y := P.Rend e) ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  running v := ⟨some v,here Z v,h.running v⟩

theorem bound (i : h.decomp.Bag) : (h.decomp.bag i).card ≤ k+1 := by
  change (entries Z i).card ≤ k+1
  cases i with
  | none => exact Nat.zero_le _
  | some x => exact (card_insert_le ..).trans (Nat.succ_le_succ (h.size (mem_univ x)))

theorem topmost (i : Option P.V) : Above h.decomp none i := by
  obtain ⟨n,a,_⟩ := climb (up Z) (rank Z) (fun _ => True) none
    (fun j _ hj => ⟨trivial,h.decreases j hj⟩) i trivial
  exact ⟨n,a⟩

theorem above_of_mem (hx : x ∈ Z y) : Above h.decomp (some y) (some x) := by
  have st : ∀ i, (∃ w ∈ Z y, i = some w) → i ≠ some y →
      (∃ w ∈ Z y, up Z i = some w) ∧ rank Z (up Z i) < rank Z i := by
    rintro _ ⟨w,hw,rfl⟩ ne
    obtain ⟨t,ht,_,hi⟩ := h.step hw (fun e => ne (congrArg some e))
    exact ⟨⟨t,hi,ht⟩,h.decreases _ (by simp)⟩
  obtain ⟨n,a,_⟩ := climb (up Z) (rank Z) (fun i => ∃ w ∈ Z y, i = some w) (some y)
    st (some x) ⟨x,hx,rfl⟩
  exact ⟨n,a⟩

theorem linear (eq : m = .abp) : Linear h.decomp := by
  intro i j
  cases i with
  | none => exact Or.inl (h.topmost _)
  | some x =>
    cases j with
    | none => exact Or.inr (h.topmost _)
    | some y =>
      rcases h.order x y with l|r|⟨ne,_⟩
      · exact Or.inr (h.above_of_mem (l.1 (h.member x)))
      · exact Or.inl (h.above_of_mem (r.1 (h.member y)))
      · contradiction

end Zones

theorem Plan.width (p : P.Plan m k univ) : P.Width m k := by
  cases m with
  | formula => exact p
  | circuit =>
    obtain ⟨_,h⟩ := p.zones (by decide)
    exact ⟨h.decomp,h.bound⟩
  | abp =>
    obtain ⟨_,h⟩ := p.zones (by decide)
    exact ⟨h.decomp,h.linear rfl,h.bound⟩

end Pattern
end TensorFrontier.Hom
