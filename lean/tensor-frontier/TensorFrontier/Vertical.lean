import TensorFrontier.Intervals

/-! # Adding one vertical connector to a horizontal interval -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}
namespace Blocks
variable {c : Crossing E m d} {s : Sym E} {a : Aligned c} (b : Blocks a s n)
  {u v : Fin n × Fin n} {i j k : Fin n} {q : Fin d}

structure Good (u : Fin n × Fin n) (S : Finset V) : Prop where
  base_le : b.base u ⊆ S
  solid : Solid E S
  subset : S ⊆ b.base u ∪ b.region u
  unique : ∀ ⦃v x⦄, x ∈ S → x ∈ b.base v → u=v
  up : ∀ k : Fin n, u.2.val+1=k.val → ∃ x ∈ S, ∃ y ∈ b.base (u.1,k), E x y

theorem vertical (i j k : Fin n) (e : j.val+1=k.val) :
    ∃ S, b.Good (i,j) S := by
  obtain ⟨T,t,other⟩ := (b.use i j).2 j k e
  obtain ⟨x,hx,xj⟩ := t.start
  obtain ⟨y,hy,yk⟩ := t.finish
  have x0 : x ∈ b.base (i,j) := b.own (j := j) xj
  have y0 : y ∈ b.base (i,k) := b.own (j := j) yk
  have no : x ∉ b.base (i,k) := fun h => by
    have eq := congrArg Prod.snd (b.bases x0 h)
    change j=k at eq;omega
  obtain ⟨U,l,sol,m,dis,z,hz,w,hw,edge⟩ := (t.solid hx hy).entry s no y0
  have con : Solid E (b.base (i,j)) := b.coarse.solid s _ _
  refine ⟨b.base (i,j) ∪ U,subset_union_left,con.union sol x x0 m,
    union_subset_union Subset.rfl (l.trans t.inside),?_,?_⟩
  · intro v r hr h
    rcases mem_union.mp hr with u|u
    · exact b.bases u h
    obtain ⟨e1,loc⟩ := b.location (t.inside (l u)) h
    rw [b.label] at e1
    rcases other (r := v.2) (l u) loc with h2|h2
    · exact Prod.ext e1 h2.symm
    · have eq : (i,k) = v := Prod.ext e1 h2.symm
      rw [← eq] at h
      exact (disjoint_left.mp dis u h).elim
  · intro t ht
    change j.val+1=t.val at ht
    have eq : t = k := Fin.ext (ht.symm.trans e)
    subst t
    exact ⟨_,mem_union_right _ hz,_,hw,edge⟩

theorem make (u : Fin n × Fin n) : ∃ S, b.Good u S := by
  obtain ⟨i,j⟩ := u
  by_cases e : ∃ k : Fin n, j.val+1=k.val
  · exact b.vertical i j e.choose e.choose_spec
  exact ⟨b.base (i,j),Subset.rfl,b.coarse.solid s _ _,subset_union_left,
    fun _ _ h g => b.bases h g,fun k h => (e ⟨k,h⟩).elim⟩

theorem separate (p : b.Good u S) (q : b.Good v T) (hx : x ∈ S) (hy : x ∈ T) : u=v := by
  rcases mem_union.mp (p.subset hx) with l|l
  · exact (q.unique hy l).symm
  rcases mem_union.mp (q.subset hy) with r|r
  · exact p.unique hx r
  · exact b.regions l r

end Blocks
end TensorFrontier.Route
