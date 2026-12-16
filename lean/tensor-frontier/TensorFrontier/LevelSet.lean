import TensorFrontier.RowDistance

/-! # Same-level rows and repeated choices in disjoint columns -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}
namespace Transversal
variable {p : Transversal E m} {i j l o : Fin m}

theorem common_level (p : Transversal E m) (s : Sym E) {f : Fin n → Fin m}
    (inj : Function.Injective f)
    (equal : ∀ a b, p.dist s o (f a) = p.dist s o (f b)) : p.Admits f := by
  refine ⟨inj,?_⟩
  intro a b _
  obtain ⟨S,A,u,h⟩ := p.down_path s o (f a)
  obtain ⟨T,B,v,k⟩ := p.down_path s o (f b)
  obtain ⟨z,_,hz⟩ := p.meets o
  obtain ⟨x,hx,h1⟩ := A.start
  obtain ⟨y,hy,h2⟩ := B.start
  refine ⟨S ∪ T,⟨union_subset A.inside B.inside,A.solid.union B.solid z (u hz) (v hz),
    ⟨x,mem_union_left _ hx,h1⟩,⟨y,mem_union_right _ hy,h2⟩⟩,?_⟩
  intro r x hx t
  rcases mem_union.mp hx with l|l
  · exact Or.inl (inj ((h l t).resolve_right (equal r a).not_lt))
  · exact Or.inr (inj ((k l t).resolve_right (equal r b).not_lt))

theorem choose_rows (p : Transversal E m) (s : Sym E) (size : n*n < m) :
    ∃ f : Fin n → Fin m, p.Admits f := by
  let o : Fin m := ⟨0,by omega⟩
  by_cases big : ∃ i, n ≤ p.dist s o i
  · obtain ⟨i,h⟩ := big
    exact p.long_path s h
  push Not at big
  let g (i) : Fin n := ⟨p.dist s o i,big i⟩
  obtain ⟨j,X,sz,eq⟩ := many_same g (k := n) (by simpa)
  let f := X.orderEmbOfCardLe sz.le
  refine ⟨f,p.common_level (o := o) s f.injective ?_⟩
  intro a b
  exact congrArg Fin.val ((eq _ (X.orderEmbOfCardLe_mem sz.le a)).trans
    (eq _ (X.orderEmbOfCardLe_mem sz.le b)).symm)

end Transversal

variable {c : Crossing E m d}

structure Blocks (a : Aligned c) (s : Sym E) (n : ℕ) where
  row : Fin n → Fin m
  inj : Function.Injective row
  pick : Fin n × Fin n → Fin d
  unique : Function.Injective pick
  block : Fin d → Fin n
  mono : Monotone block
  label : ∀ i j, block (pick (i,j)) = i
  use : ∀ i j, (a.column s (pick (i,j))).Admits row

theorem select (a : Aligned c) (s : Sym E) (pos : 0 < n) (rows : n*n < m)
    (cols : Fintype.card (Fin n → Fin m) * (n*n) < d) :
    Nonempty (Blocks a s n) := by
  choose F H using fun i => (a.column s i).choose_rows s rows
  obtain ⟨f,X,sz,eq⟩ := many_same F cols
  let pick (z : Fin n × Fin n) := X.orderEmbOfCardLe sz.le (finProdFinEquiv z)
  have unique : Function.Injective pick :=
    (X.orderEmbOfCardLe sz.le).injective.comp finProdFinEquiv.injective
  have use (i j) : (a.column s (pick (i,j))).Admits f := by
    have hv : F (pick (i,j)) = f := eq _ (X.orderEmbOfCardLe_mem _ _)
    rw [← hv];exact H _
  let P (i : Fin n) (t : ℕ) := ∃ j, (pick (i,j)).val = t
  have ord (i j : Fin n) (lt : i < j) (u v) (hu : P i u) (hv : P j v) : u < v := by
    obtain ⟨k,rfl⟩ := hu
    obtain ⟨l,rfl⟩ := hv
    change pick (i,k) < pick (j,l)
    apply (X.orderEmbOfCardLe sz.le).strictMono
    simp [Fin.lt_def]
    have h := Nat.mul_le_mul_right n (show i.val+1 ≤ j.val from lt)
    rw [Nat.succ_mul] at h
    have h' := Nat.mul_le_mul_left n (show i.val+1 ≤ j.val from lt)
    rw [Nat.mul_succ] at h'
    omega
  obtain ⟨b,mono,corr⟩ := interpolate pos P ord
  let z : Fin n := ⟨0,pos⟩
  exact ⟨⟨f,(use z z).1,pick,unique,fun t => b t.val,
    fun _ _ le => mono le,fun i j => corr _ _ ⟨j,rfl⟩,use⟩⟩

end TensorFrontier.Route
