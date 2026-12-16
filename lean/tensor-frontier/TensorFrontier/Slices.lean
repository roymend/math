import TensorFrontier.OrderedGrid

/-! # Partitioning disjoint rows into connected intervals -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

theorem interpolate (hn : 0 < n) (P : Fin n → ℕ → Prop)
    (ord : ∀ i j, i < j → ∀ a b, P i a → P j b → a < b) :
    ∃ f : ℕ → Fin n, Monotone f ∧ ∀ i a, P i a → f a = i := by
  let z : Fin n := ⟨n-1,by omega⟩
  let T (a : ℕ) := insert z (univ.filter fun i => ∃ b, a ≤ b ∧ P i b)
  have ne (a) : (T a).Nonempty := insert_nonempty ..
  let f (a) := (T a).min' (ne a)
  have m (a) : f a ∈ T a := min'_mem _ _
  refine ⟨f,?_,?_⟩
  · intro a b le
    apply min'_le
    rcases mem_insert.mp (m b) with h|u
    · exact mem_insert.mpr (.inl h)
    obtain ⟨v,hv,w⟩ := (mem_filter.mp u).2
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,v,le.trans hv,w⟩)
  · intro i a h
    refine le_antisymm (min'_le _ i (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_univ _,a,le_rfl,h⟩))) ?_
    by_contra! l
    rcases mem_insert.mp (m a) with e|u
    · have top : i ≤ z := by change i.val ≤ n-1;omega
      exact l.not_ge (top.trans e.ge)
    obtain ⟨v,hv,w⟩ := (mem_filter.mp u).2
    exact hv.not_gt (ord _ _ l _ _ w h)

structure Slices (g : Rails E U A B m) (d : ℕ) where
  label : Fin m → ℕ → Fin d
  mono : ∀ r, Monotone (label r)
  all : ∀ r j, ∃ a ≤ (g.row r).len, label r a = j

namespace Slices
variable {g : Rails E U A B m} (u : Slices g d)
  {i j : Fin d} {p q : Fin m}

def part (p : Fin m) (i : Fin d) :=
  ((range ((g.row p).len+1)).filter fun t => u.label p t = i).image (g.row p).node

theorem mem : x ∈ u.part p i ↔
    ∃ a ≤ (g.row p).len, u.label p a = i ∧ (g.row p).node a = x := by
  simp only [part,mem_image,mem_filter,mem_range,Nat.lt_succ_iff,and_assoc]

theorem ne (p i) : (u.part p i).Nonempty := by
  obtain ⟨a,hv,h⟩ := u.all p i
  exact ⟨_,u.mem.mpr ⟨a,hv,h,rfl⟩⟩

theorem sep (h : x ∈ u.part p i) (k : x ∈ u.part q j) : p=q ∧ i=j := by
  obtain ⟨a,ha,h1,rfl⟩ := u.mem.mp h
  obtain ⟨b,hb,h2,e⟩ := u.mem.mp k
  have eq := g.sep _ hb _ ha e
  subst q
  obtain rfl := (g.row _).simple _ hb _ ha e
  exact ⟨rfl,h1.symm.trans h2⟩

theorem join {a b} (l : a ≤ b) (r : b ≤ (g.row p).len)
    (h : u.label p a = i) (k : u.label p b = i) :
    Reach E (u.part p i) ((g.row p).node a) ((g.row p).node b) := by
  apply (g.row p).line.segment _ l r
  intro t ht tb
  have eq := le_antisymm (((u.mono p) tb).trans k.le) (h.ge.trans ((u.mono p) ht))
  exact u.mem.mpr ⟨t,tb.trans r,eq,rfl⟩

theorem solid (s : Sym E) (p i) : Solid E (u.part p i) := by
  intro x hx y hy
  obtain ⟨a,ha,h1,rfl⟩ := u.mem.mp hx
  obtain ⟨b,hb,h2,rfl⟩ := u.mem.mp hy
  rcases le_total a b with l|l
  · exact u.join l hb h1 h2
  · exact (u.join l ha h2 h1).rev s

theorem adjacent (p) (e : i.val+1 = j.val) :
    ∃ x ∈ u.part p i, ∃ y ∈ u.part p j, E x y := by
  obtain ⟨a,ha,h1⟩ := u.all p i
  obtain ⟨b,hb,h2⟩ := u.all p j
  have h : ∃ t, u.label p t = j := ⟨b,h2⟩
  have above : a < Nat.find h := by
    by_contra! le
    have t := u.mono p le
    rw [Nat.find_spec h,h1] at t
    omega
  have below := Nat.find_min' h h2
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt above).ne'
  have f := Nat.find_spec h
  rw [hv] at above below f
  have pre : u.label p v = i := by
    have l := u.mono p (show a ≤ v by omega)
    have r := u.mono p (show v ≤ v+1 by omega)
    have ne : u.label p v ≠ j := fun eq => by have := Nat.find_min' h eq;omega
    rw [h1] at l;rw [f] at r;omega
  have c : v < (g.row p).len := by omega
  exact ⟨_,u.mem.mpr ⟨v,c.le,pre,rfl⟩,_,u.mem.mpr ⟨v+1,c,f,rfl⟩,(g.row p).step _ c⟩

end Slices
end TensorFrontier.Route
