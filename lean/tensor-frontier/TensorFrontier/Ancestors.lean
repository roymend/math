import TensorFrontier.Width

/-! # Topmost bags and ancestors -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

variable {D : P.Bags} {a b c : D.Bag}

theorem Above.refl (a : D.Bag) : Above D a a := ⟨0,rfl⟩

theorem Above.trans (h : Above D a b) (g : Above D b c) : Above D a c := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i+j,by rw [Function.iterate_add_apply,hj,hi]⟩

theorem Above.iterates (c : D.Bag) {i j : ℕ} (le : i ≤ j) :
    Above D (D.parent^[j] c) (D.parent^[i] c) :=
  ⟨j-i,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel le]⟩

theorem Above.compare (h : Above D a c) (g : Above D b c) :
    Above D a b ∨ Above D b a := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact (le_total j i).imp (iterates _) (iterates _)

theorem Above.level_or (h : Above D a b) : a=b ∨ D.level a < D.level b := by
  obtain ⟨i,rfl⟩ := h
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    by_cases e : D.parent^[i] b = D.root
    · rw [e,D.parent_root,← e]
      exact ih
    · have ht := D.parent_lt _ e
      rcases ih with eq|lt
      · exact Or.inr (ht.trans_eq (congrArg D.level eq))
      · exact Or.inr (ht.trans lt)

theorem Above.le (h : Above D a b) : D.level a ≤ D.level b :=
  h.level_or.elim (fun e => le_of_eq (congrArg D.level e)) LT.lt.le

theorem Above.sort (h : Above D a b ∨ Above D b a) (le : D.level a ≤ D.level b) :
    Above D a b := by
  rcases h with h|h
  · exact h
  · obtain e|e := h.level_or
    · subst b; exact Above.refl _
    · exact (e.not_ge le).elim

theorem Above.antisymm (h : Above D a b) (g : Above D b a) : a=b :=
  h.level_or.resolve_right (not_lt.mpr g.le)

def apex (D : P.Bags) (x : P.V) := (D.running x).choose

theorem at_apex (D : P.Bags) (x : P.V) : x ∈ D.bag (apex D x) :=
  (D.running x).choose_spec.1

theorem above_of_mem (h : x ∈ D.bag a) : Above D (apex D x) a := by
  obtain ⟨i,e,_⟩ := (D.running x).choose_spec.2 _ h
  exact ⟨i,e⟩

theorem between_mem (h : x ∈ D.bag b) (up : Above D (apex D x) a)
    (down : Above D a b) : x ∈ D.bag a := by
  obtain ⟨i,e,g⟩ := (D.running x).choose_spec.2 _ h
  obtain ⟨j,rfl⟩ := down
  rcases le_total j i with le|le
  · exact g _ le
  · have z := Above.iterates (D := D) b le
    rw [e] at z
    rw [z.antisymm up]
    exact at_apex _ _

theorem shared_bag (D : P.Bags) (h : P.Adj x y) :
    ∃ a, x ∈ D.bag a ∧ y ∈ D.bag a := by
  obtain ⟨e,h⟩ := h
  obtain ⟨a,l,r⟩ := D.edge_cover e
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,l,r⟩
  · exact ⟨a,r,l⟩

theorem adjacent_order (D : P.Bags) (h : P.Adj x y) :
    Above D (apex D x) (apex D y) ∨ Above D (apex D y) (apex D x) := by
  obtain ⟨_,hx,hy⟩ := shared_bag D h
  exact (above_of_mem hx).compare (above_of_mem hy)

end Pattern
end TensorFrontier.Hom
