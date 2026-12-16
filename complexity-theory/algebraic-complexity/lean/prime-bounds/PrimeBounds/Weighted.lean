import PrimeBounds.Coordinate

/-! # Differentiating a program in its right-hand side

The list records scalar multiplier *occurrences*, read from output
to input. The operand of an occurrence belongs to the earlier state.
No restriction is imposed on later uses of any value.
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [DecidableEq N]

abbrev Operand (F N : Type) := F × (N → F)

def basic (F N : Type) [Field F] [DecidableEq N] : Set (N → F) :=
  insert 0 (Set.range (fun i => Pi.single i 1))

inductive Weighted (C U : Set F) : List (Operand F N) → Set (N → F) → Prop where
  | start : Weighted C U [] (basic F N)
  | lin {l T a x y} : Weighted C U l T → a ∈ C → x ∈ T → y ∈ T →
      Weighted C U l (insert (x + a • y) T)
  | mul {l T a x} : Weighted C U l T → a ∈ U → x ∈ T →
      Weighted C U ((a,x)::l) (insert (a • x) T)

variable {C U W : Set F} {l : List (Operand F N)} {T : Set (N → F)}

theorem Weighted.enlarge (h : Weighted C U l T) (hw : U ⊆ W) : Weighted C W l T := by
  induction h with
  | start => exact .start
  | lin _ ha hx hy ih => exact ih.lin ha hx hy
  | mul _ ha hx ih => exact ih.mul (hw ha) hx

def query (x : FieldOf K N) (j : N) := partialD (.inr j) x

theorem query_diff (K N : Type) [Field K] : Differential (still K (Data N)) (query (K:=K) (N:=N)) := by
  constructor
  · intro a ha x y
    funext i
    exact congrFun ((diff K (Data N)).lin a ha x y) (.inr i)
  · intro x y
    funext i
    exact congrFun ((diff K (Data N)).mul x y) (.inr i)

theorem query_input (z : FieldOf K N) (h : z ∈ start K (Data N)) :
    query z ∈ basic (FieldOf K N) N := by
  rcases h with h | ⟨(ij|k),rfl⟩
  · exact .inl (funext fun _ => partial_still h _)
  · left
    funext j
    simp [query]
  · right
    exact ⟨k,by funext j; simp [query,Pi.single_apply,eq_comm]⟩

theorem forward_query {T : Set (FieldOf K N)} {n : ℕ}
    (h : Run (still K (Data N)) (start K (Data N)) n T) :
    ∃ (U : Set (FieldOf K N)) (p : ℕ) (w : List (Operand (FieldOf K N) N)) (V : Set (N → FieldOf K N)),
      Run (still K (Data N)) (start K (Data N)) p U ∧ T ⊆ U ∧ p ≤ 2*n ∧
      Weighted (still K (Data N)) U w V ∧ w.length ≤ 2*n ∧ ∀ x ∈ T, query x ∈ V := by
  have c := coeffs K (Data N)
  have d := query_diff K N
  induction h with
  | start => exact ⟨_,0,[],_,.start,Set.Subset.rfl,by simp,.start,by simp,query_input⟩
  | @lin n T a x y _ ha hx hy ih =>
    obtain ⟨U,p,w,V,r,tu,hp,v,hw,hv⟩ := ih
    refine ⟨_,p,w,_,r.lin ha (tu hx) (tu hy),Set.insert_subset_insert tu,hp,
      (v.lin ha (hv _ hx) (hv _ hy)).enlarge (Set.subset_insert ..),hw,?_⟩
    rintro _ (rfl|h)
    · exact .inl (d.lin _ ha _ _)
    · exact .inr (hv _ h)
  | @mul n T x y _ hx hy ih =>
    obtain ⟨U,p,w,V,r,tu,hp,v,hw,hv⟩ := ih
    have v₁ := v.mul (tu hx) (hv _ hy)
    have v₂ := v₁.mul (tu hy) (.inr (hv _ hx))
    have v₃ := v₂.lin c.one (.inr (.inl rfl)) (.inl rfl)
    refine ⟨_,_,_,_,r.mul (tu hx) (tu hy),Set.insert_subset_insert tu,by omega,
      v₃.enlarge (Set.subset_insert ..),by simp; omega,?_⟩
    rintro _ (rfl|h)
    · left
      rw [d.mul,one_smul]
    · exact .inr (.inr (.inr (hv _ h)))
  | @div n T x y _ hx hy hn ih =>
    obtain ⟨U,p,w,V,r,tu,hp,v,hw,hv⟩ := ih
    have r₁ := r.div (tu hx) (tu hy) hn
    have r₂ := r₁.div (r₁.subset (c.sub c.one)) (.inr (tu hy)) hn
    let W := insert (1/y) (insert (x/y) U)
    have uw : U ⊆ W := fun _ h => .inr (.inr h)
    have v₁ := (v.enlarge uw).mul (a:=x/y) (.inr (.inl rfl)) (hv _ hy)
    have v₂ := v₁.lin c.neg (.inr (hv _ hx)) (.inl rfl)
    have v₃ := v₂.mul (a:=1/y) (.inl rfl) (.inl rfl)
    refine ⟨W,_,_,_,r₂,(Set.insert_subset_insert tu).trans (Set.subset_insert ..),by omega,
      v₃,by simp; omega,?_⟩
    rintro _ (rfl|h)
    · left
      simpa [smul_add,smul_smul] using d.quotient (x:=x) hn 1
    · exact .inr (.inr (.inr (hv _ h)))

end Solve
end Circuit
end PrimeBounds
