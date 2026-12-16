import TensorFrontier.RowGraph

/-! # Two ways to obtain many usable rows in one column -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}
namespace Transversal
variable {p : Transversal E m} {i j l o : Fin m}

def dist (p : Transversal E m) (s : Sym E) (o i : Fin m) :=
  Nat.find (p.connected_rows s i o).line

theorem shortest (p : Transversal E m) (s : Sym E) (o i : Fin m) :
    ∃ f, Line p.Step univ i o (p.dist s o i) f :=
  Nat.find_spec (p.connected_rows s i o).line

theorem le_dist (s : Sym E) {f : ℕ → Fin m} (l : Line p.Step univ i o n f) :
    p.dist s o i ≤ n :=
  Nat.find_min' (p.connected_rows s i o).line ⟨f,l⟩

theorem previous (p : Transversal E m) (s : Sym E) (ne : i ≠ o) :
    ∃ j, p.Step i j ∧ p.dist s o j < p.dist s o i := by
  obtain ⟨f,l⟩ := p.shortest s o i
  cases e : p.dist s o i with
  | zero =>
    rw [e] at l
    exact (ne (l.first.symm.trans l.last)).elim
  | succ n =>
    rw [e] at l
    refine ⟨f 1,?_,Nat.lt_succ_of_le (le_dist s (f := fun t => f (t+1)) ?_)⟩
    · rw [← l.first];exact l.step _ (by omega)
    · exact ⟨rfl,l.last,fun _ _ => mem_univ _,fun t ht => l.step _ (by omega)⟩

def Admits (p : Transversal E m) (f : Fin n → Fin m) :=
  Function.Injective f ∧ ∀ a b : Fin n, a.val+1 = b.val →
    ∃ T, Pack E p.zone (p.row (f a)) (p.row (f b)) T ∧
      ∀ ⦃r x⦄, x ∈ T → x ∈ p.row (f r) → r=a ∨ r=b

theorem long_path (p : Transversal E m) (s : Sym E) (big : n ≤ p.dist s o i) :
    ∃ f : Fin n → Fin m, p.Admits f := by
  obtain ⟨g,l⟩ := p.shortest s o i
  have increasing {a b} (lt : a < b) (u : b ≤ p.dist s o i) (eq : g a = g b) : False := by
    obtain ⟨_,k⟩ := l.bypass lt u eq
    have := le_dist s k
    omega
  let f (a : Fin n) := g a.val
  have inj : Function.Injective f := by
    intro a b eq
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact (increasing h (by omega) eq).elim
    · exact Fin.ext h
    · exact (increasing h (by omega) eq.symm).elim
  refine ⟨f,inj,?_⟩
  intro a b e
  have h : p.Step (f a) (f b) := by
    unfold f
    rw [← e]
    exact l.step _ (by omega)
  obtain ⟨T,r,sep⟩ := h
  exact ⟨T,{r with inside := r.inside.trans p.col_sub},fun _ _ u v => (sep u v).imp
    (fun eq => inj eq) (fun eq => inj eq)⟩

theorem down_path (p : Transversal E m) (s : Sym E) (o i : Fin m) :
    ∃ T, Pack E p.zone (p.row i) (p.row o) T ∧ p.row o ⊆ T ∧
      ∀ ⦃v x⦄, x ∈ T → x ∈ p.row v → v=i ∨ p.dist s o v < p.dist s o i := by
  induction i using WellFounded.induction (measure (p.dist s o)).wf with
  | h i ih =>
    by_cases e : i = o
    · subst i
      obtain ⟨x,_,hx⟩ := p.meets o
      exact ⟨p.row o,⟨p.row_sub _,p.solid _,⟨x,hx,hx⟩,⟨x,hx,hx⟩⟩,Subset.rfl,
        fun _ _ u v => Or.inl (p.sep v u)⟩
    obtain ⟨j,⟨S,a,u⟩,lt⟩ := p.previous s e
    obtain ⟨T,b,inc,v⟩ := ih j lt
    obtain ⟨x,hx,xi⟩ := a.start
    obtain ⟨y,hy,yj⟩ := a.finish
    obtain ⟨z,hz,zj⟩ := b.start
    obtain ⟨w,hw,wo⟩ := b.finish
    have sol := (a.solid.union (p.solid j) y hy yj).union b.solid z (mem_union_right _ zj) hz
    refine ⟨(S ∪ p.row j) ∪ T,⟨union_subset (union_subset (a.inside.trans p.col_sub)
      (p.row_sub _)) b.inside,sol,⟨x,mem_union_left _ (mem_union_left _ hx),xi⟩,
      ⟨w,mem_union_right _ hw,wo⟩⟩,inc.trans subset_union_right,?_⟩
    intro r t ht t1
    have dj (e : r=j) : p.dist s o r < p.dist s o i := e.symm ▸ lt
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with q|q
      · exact (u q t1).imp_right dj
      · exact Or.inr (dj (p.sep t1 q))
    · exact Or.inr ((v h t1).elim dj fun t => t.trans lt)

end Transversal
end TensorFrontier.Route
