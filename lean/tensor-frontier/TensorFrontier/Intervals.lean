import TensorFrontier.LevelSet

/-! # Horizontal intervals and the last edge of a vertical link -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

/-- Stop just before the first visit to B. -/
theorem Reach.entry (s : Sym E) (p : Reach E U x y) (out : x ∉ B) (inn : y ∈ B) :
    ∃ T ⊆ U, Solid E T ∧ x ∈ T ∧ Disjoint T B ∧ ∃ u ∈ T, ∃ v ∈ B, E u v := by
  induction p with
  | stay => contradiction
  | @step x y z hx e _ ih =>
    by_cases h : y ∈ B
    · exact ⟨{x},singleton_subset_iff.mpr hx,solid_one _,mem_singleton_self _,
        by simp [out],x,mem_singleton_self _,y,h,e⟩
    obtain ⟨T,l,r,m,d,u,hu,v,hv,g⟩ := ih h inn
    exact ⟨insert x T,insert_subset hx l,r.insert_adj s m (s e),mem_insert_self ..,
      by simp [out,d],u,mem_insert_of_mem hu,v,hv,g⟩

namespace Blocks
variable {c : Crossing E m d} {s : Sym E} {a : Aligned c} (b : Blocks a s n)
  {u v : Fin n × Fin n} {i j k : Fin n} {q : Fin d}

def coarse : Slices c.rows n where
  label r t := b.block (a.label r t)
  mono r := b.mono.comp (a.mono r)
  all r i := by
    obtain ⟨t,h,e⟩ := a.all r (b.pick (i,i))
    exact ⟨t,h,by rw [e,b.label]⟩

def base (u : Fin n × Fin n) := b.coarse.part (b.row u.2) u.1
def region (u : Fin n × Fin n) := (a.column s (b.pick u)).zone

theorem regions (h : x ∈ b.region u) (g : x ∈ b.region v) : u = v :=
  b.unique (a.disjoint s h g)

theorem bases (h : x ∈ b.base u) (g : x ∈ b.base v) : u = v :=
  let eq := b.coarse.sep h g
  Prod.ext eq.2 (b.inj eq.1)

theorem part_le {r : Fin m} (hx : x ∈ a.part r q) :
    x ∈ b.coarse.part r (b.block q) := by
  obtain ⟨t,ht,e,rfl⟩ := a.mem.mp hx
  exact b.coarse.mem.mpr ⟨t,ht,congrArg b.block e,rfl⟩

theorem own {i j k} : a.part (b.row k) (b.pick (i,j)) ⊆ b.base (i,k) := by
  intro x hx
  have h := b.part_le hx
  rw [b.label] at h
  exact h

theorem location (hx : x ∈ (a.column s q).zone) (hy : x ∈ b.base u) :
    b.block q = u.1 ∧ x ∈ a.part (b.row u.2) q := by
  obtain ⟨t,ht,e,rfl⟩ := b.coarse.mem.mp hy
  let l := a.label (b.row u.2) t
  have h : (c.rows.row (b.row u.2)).node t ∈ a.part (b.row u.2) l :=
    a.mem.mpr ⟨t,ht,rfl,rfl⟩
  have eq : l = q := a.disjoint s (i := l) (j := q)
    ((a.column s l).row_sub (b.row u.2) h) hx
  subst q
  exact ⟨e,h⟩

theorem horizontal (j) (hk : i.val+1=k.val) :
    ∃ x ∈ b.base (i,j), ∃ y ∈ b.base (k,j), E x y :=
  b.coarse.adjacent (b.row j) hk

end Blocks
end TensorFrontier.Route
