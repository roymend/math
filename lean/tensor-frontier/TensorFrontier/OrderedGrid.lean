import TensorFrontier.Yardstick
import Mathlib.Combinatorics.Pigeonhole

/-! # A common ordered crossing or a linkage avoiding one column -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

theorem many_same [Fintype I] (f : Fin N → I) (big : Fintype.card I * k < N) :
    ∃ i, ∃ X : Finset (Fin N), k < X.card ∧ ∀ x ∈ X, f x = i := by
  obtain ⟨i,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f
    (show Fintype.card I*k < Fintype.card (Fin N) by simpa)
  exact ⟨i,_,h,fun _ hx => (mem_filter.mp hx).2⟩

theorem select_rows {Q : Fin h → Prop} [DecidablePred Q]
    (hc : m ≤ (univ.filter Q).card) :
    ∃ f : Fin m → Fin h, Function.Injective f ∧ ∀ i, Q (f i) :=
  ⟨_,((univ.filter Q).orderEmbOfCardLe hc).injective,fun i =>
    (mem_filter.mp ((univ.filter Q).orderEmbOfCardLe_mem hc i)).2⟩

structure Crossing (E : V → V → Prop) (m d : ℕ) where
  site : Finset V
  rows : Rails E site site site m
  cols : Columns E site (Fin d)
  meets : ∀ i j, (rows.row i).Hit (cols.bag j)
  order : ∀ j k, j < k → rows.Ordered (cols.bag j) (cols.bag k)

def Rails.restrict (g : Rails D U A B h) (sub : ∀ ⦃a b⦄, D a b → E a b)
    (f : Fin m → Fin h) (inj : Function.Injective f) : Rails E U U U m where
  row i := let q := g.row (f i)
           ⟨q.len,q.node,q.mem 0 (Nat.zero_le _),q.mem _ le_rfl,q.mem,
             fun _ l => sub (q.step _ l),q.simple⟩
  sep _ _ _ a _ b e := inj (g.sep _ a _ b e)

theorem crossing_of_many {p : Columns E U J} (c : Critical p A B h D)
    (g : Rails D U A B h) (pos : 0 < m)
    {X : Finset J} (sz : d*(2*h) ≤ X.card)
    {f : Fin m → Fin h} (inj : Function.Injective f)
    (all : ∀ j ∈ X, ∀ i, (g.row (f i)).Hit (p.bag j)) :
    Nonempty (Crossing E m d) := by
  obtain ⟨v,u,mem,le⟩ := c.sequence (g := g) (fun j hj => all j hj ⟨0,pos⟩) sz
  exact ⟨⟨U,g.restrict c.sub f inj,p.sub v u,fun i j => all _ (mem j) i,
    fun j k l i => le j k l (f i)⟩⟩

theorem Rails.avoiding (g : Rails D U A B h) (s : Sym D) (sub : ∀ ⦃a b⦄, D a b → E a b)
    (S : Finset V) (enough : k+m ≤ h) (bad : ¬ Linked E (U \ S) A B k) :
    ∃ f : Fin m → Fin h, Function.Injective f ∧ ∀ i, (g.row (f i)).Hit S := by
  let Q (i) := (g.row i).Hit S
  have cnt := card_filter_add_card_filter_not (s := univ) Q
  rw [card_univ,Fintype.card_fin] at cnt
  by_cases q : m ≤ (univ.filter Q).card
  · exact select_rows (Q := Q) q
  obtain ⟨f,u,a⟩ := select_rows (Q := fun i => ¬Q i)
    (show k ≤ (univ.filter fun i => ¬Q i).card by omega)
  exfalso
  apply bad
  refine ⟨⟨fun i => (g.row (f i)).range,?_,?_⟩⟩
  · intro i
    have t := (g.row (f i)).pack s
    refine ⟨?_,t.solid.enlarge sub,t.start,t.finish⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (g.row _).mem_range.mp hx
    exact mem_sdiff.mpr ⟨(g.row _).mem _ hj,fun z => a i ⟨j,hj,z⟩⟩
  · intro i j x hx hy
    obtain ⟨a,ha,rfl⟩ := (g.row _).mem_range.mp hx
    obtain ⟨b,hb,e⟩ := (g.row _).mem_range.mp hy
    exact u (g.sep _ ha _ hb e.symm)

end TensorFrontier.Route
