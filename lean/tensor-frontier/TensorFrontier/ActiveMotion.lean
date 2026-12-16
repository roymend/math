import TensorFrontier.ExteriorMasks

/-! # The four masks ignore the names of the active slots -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

variable {X Y : Type} [Fintype X] [Fintype Y] {M : X → Y → Bool} {k q : ℕ}
  (A : Side M k q) (B : Side (Function.swap M) k q)

def Side.Fixes (p : Equiv.Perm X) := ∀ x, A.Out x → p x = x

variable {A B} {p : Equiv.Perm X} {r : Equiv.Perm Y}

omit [Fintype Y] in
theorem Side.Fixes.out (u : A.Fixes p) (x : X) : A.Out (p x) ↔ A.Out x := by
  constructor
  · intro h
    have e := p.injective (u _ h)
    exact e ▸ h
  intro h
  rwa [u _ h]

omit [Fintype Y] in
theorem Side.Fixes.active (u : A.Fixes p) (x : X) : p x ∈ A.active ↔ x ∈ A.active :=
  not_iff_not.mp (u.out x)

theorem lock_move (u : A.Fixes p) (v : B.Fixes r) (x y) :
    locked A B (p x) (r y) ↔ locked A B x y := by
  unfold locked
  rw [u.out,v.out]
  by_cases e : B.Out y
  · rw [v _ e]
  simp [e]

theorem locked_value (u : A.Fixes p) (v : B.Fixes r) {x y} (h : locked A B x y) :
    M (p x) (r y) = M x y := by
  rw [v _ h.1]
  by_cases e : A.Out x
  · rw [u _ e]
  have eq := h.2.resolve_left e
  have t (z) (a : z ∈ A.active) : M z y = M A.pair.base y := by
    rcases A.original a with b|b
    · rw [b]
    rw [b,eq]
  have l : x ∈ A.active := not_not.mp e
  exact (t _ ((u.active x).mpr l)).trans (t _ l).symm

theorem test_move (u : A.Fixes p) (v : B.Fixes r) (x y b) :
    (p x,r y) ∈ tests A B b ↔ (x,y) ∈ tests A B b := by
  rw [tests,mem_filter,mem_filter]
  simp only [mem_univ,true_and,frozen,lock_move u v,lock_move v u]
  by_cases f : locked A B x y ∨ locked B A y x
  · have eq : M (p x) (r y) = M x y := f.elim (locked_value u v) (locked_value v u)
    rw [eq]
  simp [f]

theorem act_probe (u : A.Fixes p) (v : B.Fixes r) (x y) :
    p x ∈ A.active ∧ probe A B = r y ↔ x ∈ A.active ∧ probe A B = y := by
  rw [u.active,show probe A B = r y ↔ probe A B = y from
    (show probe A B = r y ↔ r (probe A B) = r y by rw [v _ (probe_out A B)]).trans
      r.injective.eq_iff]

theorem mask_move (u : A.Fixes p) (v : B.Fixes r) (x y)
    {D : Mask X Y} (e : D ∈ masks A B) : (p x,r y) ∈ D ↔ (x,y) ∈ D := by
  simp [masks] at e
  rcases e with rfl|rfl|rfl|rfl
  · exact test_move u v x y true
  · exact test_move u v x y false
  · simpa [rowProbe] using act_probe u v x y
  · simpa [colProbe,and_comm] using act_probe v u y x

theorem active_match (u : A.Fixes p) (v : B.Fixes r) :
    Chosen M (masks A B) (permuted M (p,r)) := by
  intro D e
  apply card_bij' (fun z _ => (p z.1,r z.2)) (fun z _ => (p.symm z.1,r.symm z.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mask_move u v _ _ e).mpr a,b⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨a,b⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨(mask_move u v _ _ e).mp ?_,?_⟩
    · simpa using a
    · simpa [permuted] using b
  · intro z _
    simp
  · intro z _
    simp

end TensorFrontier.Hom.Inj.Saturated
