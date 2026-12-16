import TensorFrontier.Splice

/-!
# Deleting a vertex or a terminal pair

In the absence of a nontrivial tight cut one can simply remove an
internal vertex. If all vertices are terminals and the ends are
disjoint, an edge between the two sets can be reserved and both ends
deleted. These reductions only need induction on vertices.
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}

def Tight (E : V → V → Prop) (U A B : Finset V) (k : ℕ) :=
  ∃ c : Cut E U A B, c.wall.card = k ∧ c.left.Nonempty ∧ c.right.Nonempty

def Cut.restore (c : Cut E (U \ S) A B) : Cut E U A B :=
  ⟨c.left,c.right,c.ls.trans sdiff_subset,c.rs.trans sdiff_subset,c.apart,c.no,c.src,c.dst⟩

theorem Cut.restore_le (c : Cut E (U \ S) A B) :
    c.restore.wall.card ≤ c.wall.card + S.card := by
  apply le_trans _ (card_union_le c.wall S)
  apply card_le_card
  intro x h
  obtain ⟨hu,hl,hr⟩ := c.restore.in_wall.mp h
  by_cases hs : x ∈ S
  · exact mem_union_right _ hs
  exact mem_union_left _ (c.in_wall.mpr ⟨mem_sdiff.mpr ⟨hu,hs⟩,hl,hr⟩)

theorem Enough.erase (h : Enough E U A B (k+1)) (x : V) : Enough E (U \ {x}) A B k := by
  intro c
  simpa using h c.restore |>.trans c.restore_le

theorem Cut.active (c : Cut E U A B) (b : c.wall.card ≤ (A ∩ U).card)
    (hx : x ∈ c.wall) (ha : x ∉ A) : c.left.Nonempty := by
  by_contra! hn
  have sub : A ∩ U ⊂ c.wall := by
    refine ⟨fun v hv => ?_,fun h => ha (mem_inter.mp (h hx)).1⟩
    obtain ⟨a,u⟩ := mem_inter.mp hv
    exact c.in_wall.mpr ⟨u,by simp [hn],c.src a⟩
  exact b.not_gt (card_lt_card sub)

theorem Enough.drop (h : Enough E U A B k) (s : Sym E) (nt : ¬Tight E U A B k)
    (sub : S ⊆ U) (a : ∃ x ∈ S, x ∉ A) (b : ∃ y ∈ S, y ∉ B)
    (hsize : n + S.card ≤ k+1) : Enough E (U \ S) A B n := by
  intro c
  by_contra! lt
  have hu := h c.restore
  have he : c.restore.wall.card = k := by have := c.restore_le;omega
  have hs : S ⊆ c.restore.wall := by
    intro x hx
    exact c.restore.in_wall.mpr ⟨sub hx,fun l => (mem_sdiff.mp (c.ls l)).2 hx,
      fun r => (mem_sdiff.mp (c.rs r)).2 hx⟩
  obtain ⟨x,hx,ha⟩ := a
  obtain ⟨y,hy,hb⟩ := b
  apply nt
  exact ⟨c.restore,he,c.restore.active (he.le.trans h.start) (hs hx) ha,
    (c.restore.swap s).active (by rw [Cut.swap_wall,he];exact (h.rev s).start)
      (by rw [Cut.swap_wall];exact hs hy) hb⟩

theorem strict_drop (sub : S ⊆ U) (ne : S.Nonempty) : (U \ S).card < U.card := by
  rw [card_sdiff_of_subset sub]
  have := card_le_card sub
  have := card_pos.mpr ne
  omega

theorem Linked.grow (p : Linked E (U \ S) A B k)
    (one : Pack E U A B S) : Linked E U A B (k+1) := by
  obtain ⟨q⟩ := p
  let b : Fin (k+1) → Finset V := Fin.cons S q.bag
  refine ⟨⟨b,?_,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact one
    | succ j => simpa only [b,Fin.cons_succ] using! (q.bigger (T := U) sdiff_subset).ok j
  · intro i j v hi hj
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [b,Fin.cons_succ,Fin.cons_zero] at hi hj
    · rfl
    · exact ((mem_sdiff.mp ((q.ok _).inside hj)).2 hi).elim
    · exact ((mem_sdiff.mp ((q.ok _).inside hi)).2 hj).elim
    · exact congrArg Fin.succ (q.sep hi hj)

end TensorFrontier.Route
