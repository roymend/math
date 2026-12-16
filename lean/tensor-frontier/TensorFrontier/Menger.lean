import TensorFrontier.DropCut

/-!
# Vertex Menger for finite regions

The source and sink sets can intersect and need not be contained in
the region. No maximization or flow integrality theorem is used.
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}

theorem shrink (sub : S ⊆ U) (ne : S.Nonempty) : U \ S ⊂ U :=
  ⟨sdiff_subset,fun rev => (strict_drop sub ne).not_ge (card_le_card rev)⟩

private theorem direct (h : Enough E U A B (k+1))
    (dis : ∀ x ∈ U, x ∈ A → x ∉ B) (cover : ∀ x ∈ U, x ∈ A ∨ x ∈ B) :
    ∃ x ∈ U, x ∈ A ∧ ∃ y ∈ U, y ∈ B ∧ E x y := by
  by_contra! hn
  let c : Cut E U A B :=
    ⟨A ∩ U,B ∩ U,inter_subset_right,inter_subset_right,
      fun x hx hy => dis x (mem_inter.mp hx).2 (mem_inter.mp hx).1 (mem_inter.mp hy).1,
      fun x hx y hy => hn x (mem_inter.mp hx).2 (mem_inter.mp hx).1 y
        (mem_inter.mp hy).2 (mem_inter.mp hy).1,
      fun x hx hy => dis x (mem_inter.mp hy).2 hx (mem_inter.mp hy).1,
      fun x hx hy => dis x (mem_inter.mp hy).2 (mem_inter.mp hy).1 hx⟩
  have e : c.wall = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨u,l,r⟩ := c.in_wall.mp hx
    exact (cover x u).elim (fun ha => l (mem_inter.mpr ⟨ha,u⟩))
      (fun hb => r (mem_inter.mpr ⟨hb,u⟩))
  have := h c
  simp [e] at this

theorem menger (s : Sym E) (h : Enough E U A B k) : Linked E U A B k := by
  induction U using Finset.strongInductionOn generalizing A B k with
  | _ U ih =>
    cases k with
    | zero =>
      exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
    | succ k =>
      by_cases tight : Tight E U A B (k+1)
      · obtain ⟨c,eq,l,r⟩ := tight
        exact splice c eq
          (ih _ (shrink c.rs r) (c.first_half h)) (ih _ (shrink c.ls l) (c.second_half s h))
      by_cases common : ∃ x ∈ U, x ∈ A ∧ x ∈ B
      · obtain ⟨x,hx,ha,hb⟩ := common
        have sub : {x} ⊆ U := singleton_subset_iff.mpr hx
        exact (ih _ (shrink sub (singleton_nonempty _)) (h.erase x)).grow
          ⟨sub,solid_one _,⟨x,mem_singleton_self _,ha⟩,⟨x,mem_singleton_self _,hb⟩⟩
      by_cases cov : ∀ x ∈ U, x ∈ A ∨ x ∈ B
      · push Not at common
        obtain ⟨x,hx,ha,y,hy,hb,e⟩ := direct h common cov
        have sub : {x,y} ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
        have hy' : y ∉ A := fun a => common y hy a hb
        have hx' := common x hx ha
        have size : k + ({x,y} : Finset V).card ≤ k+1+1 := by
          have hh := card_insert_le x ({y} : Finset V)
          rw [card_singleton] at hh
          omega
        have h' := h.drop s tight sub ⟨y,by simp,hy'⟩ ⟨x,by simp,hx'⟩ size
        apply (ih _ (shrink sub (insert_nonempty ..)) h').grow
        refine ⟨sub,?_,⟨x,by simp,ha⟩,⟨y,by simp,hb⟩⟩
        simpa using (solid_one x).bridge (solid_one y) s
          (mem_singleton_self _) (mem_singleton_self _) e
      push Not at cov
      obtain ⟨x,hx,ha,hb⟩ := cov
      have sub : {x} ⊆ U := singleton_subset_iff.mpr hx
      have h' := h.drop (n := k+1) s tight sub ⟨x,by simp,ha⟩ ⟨x,by simp,hb⟩ (by simp)
      obtain ⟨p⟩ := ih _ (shrink sub (singleton_nonempty _)) h'
      exact ⟨p.bigger sdiff_subset⟩

theorem barrier (s : Sym E) (h : ¬Linked E U A B k) : ∃ c : Cut E U A B, c.wall.card < k := by
  by_contra! hn
  exact h (menger s hn)

end TensorFrontier.Route
