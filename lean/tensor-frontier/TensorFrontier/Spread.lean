import TensorFrontier.Banks

/-! # Growing one connected bank to a minimum separator -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Pattern Route
namespace Mesh
variable {P : Pattern} {w k : ℕ} {x y z : P.V}

variable {I : Type} {i j : I} {C A B D S T : Finset P.V} {H : I → Finset P.V}

def spread (A D : Finset P.V) := D.filter fun x => ∃ y ∈ A, Reach P.Adj D x y

theorem spread_seed (s : A ⊆ D) : A ⊆ spread A D :=
  fun x hx => mem_filter.mpr ⟨s hx,x,hx,.stay (s hx)⟩

theorem spread_step (u : x ∈ D) (e : P.Adj x y) (hy : y ∈ spread A D) :
    x ∈ spread A D := by
  obtain ⟨z,hz,r⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨u,z,hz,.step u e r⟩

theorem spread_path (a : y ∈ A) (p : Reach P.Adj D x y) : Reach P.Adj (spread A D) x y := by
  induction p with
  | stay hy => exact .stay (mem_filter.mpr ⟨hy,_,a,.stay hy⟩)
  | step hx e _ ih => exact .step (spread_step hx e (ih a).first) e (ih a)

theorem spread_solid (s : A ⊆ D) (h : Solid P.Adj A) : Solid P.Adj (spread A D) := by
  intro x hx y hy
  obtain ⟨u,hu,r⟩ := (mem_filter.mp hx).2
  obtain ⟨v,hv,t⟩ := (mem_filter.mp hy).2
  exact ((spread_path hu r).join ((h hu hv).extend (spread_seed s))).join
    ((spread_path hv t).rev (Sweep.adjSym P))

abbrev Gap (C A B : Finset P.V) := Cut P.Adj C (near A) (near B)

def Best (q : Gap C A B) := ∀ d : Gap C A B, q.wall.card ≤ d.wall.card

theorem best_swap {q : Gap C A B} (m : Best q) : Best (q.swap (Sweep.adjSym P)) := by
  intro r
  rw [Cut.swap_wall]
  simpa only [Cut.swap_wall] using m (r.swap (Sweep.adjSym P))

theorem fill_wall (q : Gap C A B) (m : Best q) (out : ∀ x ∈ A, x ∉ C) :
    q.wall ⊆ spread A (A ∪ (C \ q.right)) := by
  let D := A ∪ (C \ q.right)
  let T := spread A D
  have notRight {x} (h : x ∈ T) : x ∉ q.right := by
    rcases mem_union.mp (mem_filter.mp h).1 with a|c
    · exact fun r => out _ a (q.rs r)
    · exact (mem_sdiff.mp c).2
  have see {x} (h : x ∈ C) (r : x ∉ q.right) : x ∈ D :=
    mem_union_right _ (mem_sdiff.mpr ⟨h,r⟩)
  let d : Gap C A B := ⟨q.left ∩ T,C \ T,inter_subset_left.trans q.ls,sdiff_subset,by
    intro x hx hr
    exact (mem_sdiff.mp hr).2 (mem_inter.mp hx).2,by
    intro x hx y hy e
    obtain ⟨l,t⟩ := mem_inter.mp hx
    obtain ⟨c,n⟩ := mem_sdiff.mp hy
    exact n (spread_step (see c (fun r => q.no l r e)) e.symm t),by
    intro x hx hr
    obtain ⟨y,hy,e⟩ := near_iff.mp hx
    obtain ⟨c,n⟩ := mem_sdiff.mp hr
    exact n (spread_step (see c (q.src hx)) e (spread_seed subset_union_left hy)),
    fun _ b l => q.dst b (mem_inter.mp l).1⟩
  have sub : d.wall ⊆ q.wall ∩ T := by
    intro x hx
    obtain ⟨h,n,r⟩ := d.in_wall.mp hx
    have t : x ∈ T := by by_contra z;exact r (mem_sdiff.mpr ⟨h,z⟩)
    exact mem_inter.mpr ⟨q.in_wall.mpr
      ⟨h,fun u => n (mem_inter.mpr ⟨u,t⟩),notRight t⟩,t⟩
  have eq : q.wall ∩ T = q.wall :=
    eq_of_subset_of_card_le inter_subset_left ((m d).trans (card_le_card sub))
  exact eq ▸ (inter_subset_right : q.wall ∩ T ⊆ T)

end Mesh
end TensorFrontier.Hom
