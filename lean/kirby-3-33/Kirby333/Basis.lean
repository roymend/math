import Mathlib

/-! The relative Nielsen move. The two ends can use different bases. -/
noncomputable section
namespace Kirby333

abbrev Free (n : ℕ) := FreeGroup (Fin n)
abbrev Both (m h : ℕ) := FreeGroup (Fin m ⊕ Fin h)

variable {m h : ℕ} {G : Type} [Group G]

def first (m h : ℕ) : Free m →* Both m h :=
  FreeGroup.lift (fun i => FreeGroup.of (.inl i))

def shear (w : Fin h → Free m) : Both m h →* Both m h :=
  FreeGroup.lift (Sum.elim (fun i => FreeGroup.of (.inl i))
    (fun j => FreeGroup.of (.inr j) * first m h (w j)))

theorem fixed (w : Fin h → Free m) (u : Free m) :
    shear w (first m h u) = first m h u := by
  have e : (shear w).comp (first m h) = first m h := by
    apply FreeGroup.ext_hom
    intro i
    simp [shear, first]
  exact DFunLike.congr_fun e u

theorem undo (w : Fin h → Free m) (u : Both m h) :
    shear (fun j => (w j)⁻¹) (shear w u) = u := by
  have e : (shear (fun j => (w j)⁻¹)).comp (shear w) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro (i|j)
    · simp [shear]
    · have aux (v : Fin h → Free m) :
          shear v (FreeGroup.of (.inr j)) = FreeGroup.of (.inr j) * first m h (v j) := by
        simp [shear]
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, aux, map_mul, fixed]
      simp [mul_assoc]
  exact DFunLike.congr_fun e u

def changeBasis (w : Fin h → Free m) : Both m h ≃* Both m h where
  toFun := shear w
  invFun := shear (fun j => (w j)⁻¹)
  left_inv := undo w
  right_inv u := by simpa using undo (fun j => (w j)⁻¹) u
  map_mul' := map_mul _

/-- A single Nielsen change interpolates directly between the two labelings. -/
theorem align (s : Free m →* G) (hs : Function.Surjective s)
    (a b : Both m h →* G) (ha : a.comp (first m h) = s) (hb : b.comp (first m h) = s) :
    ∃ e : Both m h ≃* Both m h, ∀ x, b (e x) = a x := by
  choose w hw using fun j : Fin h =>
    hs ((b (FreeGroup.of (.inr j)))⁻¹ * a (FreeGroup.of (.inr j)))
  have e : b.comp (shear w) = a := by
    apply FreeGroup.ext_hom
    rintro (i|j)
    · have eq := DFunLike.congr_fun (hb.trans ha.symm) (FreeGroup.of i)
      simpa [shear, first] using eq
    · have t : b (first m h (w j)) = s (w j) := DFunLike.congr_fun hb _
      simp [shear, t, hw]
  exact ⟨changeBasis w, DFunLike.congr_fun e⟩

theorem onto_of_first {s : Free m →* G} (hs : Function.Surjective s)
    {a : Both m h →* G} (ha : a.comp (first m h) = s) : Function.Surjective a := by
  rw [← ha] at hs
  exact fun y => (hs y).elim fun x hx => ⟨first m h x, hx⟩

/-- Realize Mathlib's finite generating set by an epimorphism from a free group. -/
theorem generators (G : Type) [Group G] [Group.FG G] :
    ∃ s : Free (Group.rank G) →* G, Function.Surjective s := by
  classical
  obtain ⟨S, hc, hS⟩ := Group.rank_spec G
  let e := Fintype.equivFinOfCardEq (α := ↥S) (by simpa using hc)
  let s : Free (Group.rank G) →* G := FreeGroup.lift (fun i => (e.symm i).val)
  refine ⟨s, MonoidHom.range_eq_top.mp ?_⟩
  apply top_unique
  rw [← hS, Subgroup.closure_le]
  intro x hx
  refine ⟨FreeGroup.of (e ⟨x, hx⟩), ?_⟩
  simp [s]

end Kirby333
