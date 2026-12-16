import TensorFrontier.Routes

/-! # Separators, saturation and the two halves of a cut -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}

namespace Cut
variable (c : Cut E U A B)

theorem in_wall : x ∈ c.wall ↔ x ∈ U ∧ x ∉ c.left ∧ x ∉ c.right := by
  simp [wall]

theorem ws : c.wall ⊆ U := sdiff_subset

theorem cases_at (h : x ∈ U) : x ∈ c.left ∨ x ∈ c.right ∨ x ∈ c.wall := by
  rw [in_wall];tauto

def swap (s : Sym E) : Cut E U B A :=
  ⟨c.right,c.left,c.rs,c.ls,fun _ hr hl => c.apart hl hr,
    fun _ hx _ hy e => c.no hy hx (s e), c.dst,c.src⟩

@[simp] theorem swap_wall (s : Sym E) : (c.swap s).wall = c.wall := by
  simp only [wall,swap,union_comm]

theorem meets (p : Pack E U A B S) : ∃ x ∈ S, x ∈ c.wall := by
  by_contra! hn
  have part (x) (hx : x ∈ S) : x ∈ c.left ∨ x ∈ c.right :=
    (c.cases_at (p.inside hx)).imp_right fun h => h.resolve_right (hn x hx)
  obtain ⟨x,hx,ha⟩ := p.start
  obtain ⟨y,hy,hb⟩ := p.finish
  apply c.dst hb
  exact (p.solid hx hy).closed (Q := fun z => z ∈ c.left)
    ((part x hx).resolve_right (c.src ha))
    (fun _ _ hl b h e => (part b h).resolve_right fun hr => c.no hl hr e)

def combine (d : Cut E (U \ c.right) A c.wall) : Cut E U A B := by
  have sub : d.left ⊆ c.left := by
    intro x hx
    obtain ⟨hU,hR⟩ := mem_sdiff.mp (d.ls hx)
    exact (c.cases_at hU).resolve_right fun h =>
      d.dst (h.resolve_left hR) hx
  refine ⟨d.left,d.right ∪ c.right,d.ls.trans sdiff_subset,
    union_subset (d.rs.trans sdiff_subset) c.rs,?_,?_,?_,fun _ h x => c.dst h (sub x)⟩
  · intro x hx
    exact fun h => (mem_union.mp h).elim (d.apart hx) (c.apart (sub hx))
  · intro x hx y hy
    exact (mem_union.mp hy).elim (fun h => d.no hx h) (fun h => c.no (sub hx) h)
  · intro x ha h
    exact (mem_union.mp h).elim (d.src ha) (c.src ha)

theorem combine_wall (d : Cut E (U \ c.right) A c.wall) :
    (c.combine d).wall = d.wall := by
  ext
  simp only [in_wall,combine,mem_sdiff,mem_union]
  tauto

theorem first_half (h : Enough E U A B k) : Enough E (U \ c.right) A c.wall k :=
  fun d => by rw [← c.combine_wall d]; exact h _

end Cut

theorem Enough.rev (h : Enough E U A B k) (s : Sym E) : Enough E U B A k :=
  fun c => by simpa using h (c.swap s)

theorem Enough.start (h : Enough E U A B k) : k ≤ (A ∩ U).card := by
  let c : Cut E U A B := ⟨∅,U \ A,empty_subset _,sdiff_subset,
    by simp,by simp,by simp +contextual,by simp⟩
  have e : c.wall = A ∩ U := by ext; simp [Cut.in_wall,c];tauto
  rw [← e];exact h c

theorem Cut.second_half (c : Cut E U A B) (s : Sym E) (h : Enough E U A B k) :
    Enough E (U \ c.left) c.wall B k := by
  have this := ((c.swap s).first_half (h.rev s)).rev s
  rw [Cut.swap_wall] at this
  exact this

end TensorFrontier.Route
