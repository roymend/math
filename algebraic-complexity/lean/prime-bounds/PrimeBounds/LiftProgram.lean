import PrimeBounds.Taylor
/-! # Extending programs to additional indeterminates -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

open scoped nonZeroDivisors

variable {J : Type}

def liftPoly (K : Type) [Field K] (f : I ↪ J) : MvPolynomial I K →+* RF K J :=
  (embed K J).comp (MvPolynomial.rename f).toRingHom

theorem lift_unit (K : Type) [Field K] (f : I ↪ J) (q : (MvPolynomial I K)⁰) :
    IsUnit (liftPoly K f q.val) := by
  have hi : Function.Injective (liftPoly K f) :=
    embed_inj.comp (MvPolynomial.rename_injective f f.injective)
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero q.property))

def extendVars (K : Type) [Field K] (f : I ↪ J) : RF K I →+* RF K J :=
  IsLocalization.lift (lift_unit K f)

@[simp] theorem extendVars_val (f : I ↪ J) (c : K) :
    extendVars K f (val K I c) = val K J c := by
  change extendVars K f (embed K I _) = _
  rw [extendVars,embed,IsLocalization.lift_eq]
  simp [liftPoly,val]

@[simp] theorem extendVars_input (f : I ↪ J) (i : I) :
    extendVars K f (input K i) = input K (f i) := by
  rw [input,extendVars,embed,IsLocalization.lift_eq]
  simp [liftPoly,input]

variable {C S T : Set F} {n : ℕ}

theorem Run.transport (h : Run C S n T) (f : F →+* K) {C' S' : Set K}
    (hc : ∀ x ∈ C, f x ∈ C') (hs : ∀ x ∈ S, f x ∈ S') :
    ∃ T', Run C' S' n T' ∧ ∀ x ∈ T, f x ∈ T' := by
  induction h with
  | start => exact ⟨S',.start,hs⟩
  | lin _ ha hx hy ih =>
    obtain ⟨U,u,w⟩ := ih
    refine ⟨_,u.lin (hc _ ha) (w _ hx) (w _ hy),?_⟩
    rintro x (rfl|hx)
    · rw [map_add,map_mul]; exact .inl rfl
    · exact .inr (w _ hx)
  | mul _ hx hy ih =>
    obtain ⟨U,u,w⟩ := ih
    refine ⟨_,u.mul (w _ hx) (w _ hy),?_⟩
    rintro x (rfl|hx)
    · rw [map_mul]; exact .inl rfl
    · exact .inr (w _ hx)
  | div _ hx hy hn ih =>
    obtain ⟨U,u,w⟩ := ih
    refine ⟨_,u.div (w _ hx) (w _ hy) ((map_ne_zero_iff f f.injective).mpr hn),?_⟩
    rintro x (rfl|hx)
    · rw [map_div₀]; exact .inl rfl
    · exact .inr (w _ hx)

theorem Run.extendVars {T : Set (RF K I)} (h : Run (constants K I) (initial (constants K I)) n T)
    (f : I ↪ J) :
    ∃ U, Run (constants K J) (initial (constants K J)) n U ∧
      ∀ x ∈ T, Circuit.extendVars K f x ∈ U := by
  apply h.transport
  · rintro _ ⟨a,rfl⟩
    exact ⟨a,(extendVars_val f a).symm⟩
  · rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
    · exact .inl ⟨a,(extendVars_val f a).symm⟩
    · exact .inr ⟨f i,(extendVars_input f i).symm⟩

theorem Run.dot (h : Run C S n T) (hz : 0 ∈ S) (ho : 1 ∈ C) (x y : J → F)
    (hx : ∀ i, x i ∈ T) (hy : ∀ i, y i ∈ T) (B : Finset J) :
    ∃ U, Run C S (n+B.card) U ∧ T ⊆ U ∧ ∑ i ∈ B, x i * y i ∈ U := by
  induction B using Finset.induction_on with
  | empty => exact ⟨T,by simpa,Set.Subset.rfl,by simpa using h.subset hz⟩
  | @insert j B hj ih =>
    obtain ⟨U,u,tu,hu⟩ := ih
    rw [Finset.card_insert_of_notMem hj,← Nat.add_assoc,Finset.sum_insert hj]
    have m := u.mul (tu (hx j)) (tu (hy j))
    refine ⟨_,m.lin ho (Set.mem_insert ..) (Set.mem_insert_of_mem _ hu),
      fun _ ht => .inr (.inr (tu ht)),?_⟩
    rw [one_mul]
    exact .inl rfl

end Circuit
end PrimeBounds
