import PrimeBounds.Program

/-!
# Backward accumulation with uncharged linear operations

At any stage we have an additive combination of differentials with
multipliers which are already available. First collect all uses of
the most recent wire, then pay for its pullback just once.
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit
variable {C S T U : Set F} {n m : ℕ} {V : Type} [AddCommGroup V] [Module F V]


structure Coeffs (C S : Set F) : Prop where
  zero : 0 ∈ S
  one : 1 ∈ C
  neg : -1 ∈ C
  sub : C ⊆ S

inductive Back (d : F → V) (T U : Set F) : V → Prop where
  | zero : Back d T U 0
  | atom {x a} : x ∈ T → a ∈ U → Back d T U (a • d x)
  | add {x y} : Back d T U x → Back d T U y → Back d T U (x+y)

variable {d : F → V} {x z : F} {v : V}

theorem addStep (h : Run C S m U) (c : Coeffs C S) {a b : F} (ha : a ∈ U) (hb : b ∈ U) :
    Run C S m (insert (a+b) U) := by
  simpa using h.lin c.one ha hb

theorem Back.mono {T' U' : Set F} (h : Back d T U v) (ht : T ⊆ T') (hu : U ⊆ U') :
    Back d T' U' v := by
  induction h with
  | zero => exact .zero
  | atom hx ha => exact .atom (ht hx) (hu ha)
  | add _ _ ih ik => exact .add ih ik

theorem Back.collect (h : Back d (insert z T) U v) (c : Coeffs C S)
    {W : Set F} (run : Run C S m W) (hw : U ⊆ W) :
    ∃ (W' : Set F) (a : F) (u : V), Run C S m W' ∧ W ⊆ W' ∧
      a ∈ W' ∧ Back d T U u ∧ v = u + a • d z := by
  induction h generalizing W with
  | zero =>
    exact ⟨W,0,0,run,Set.Subset.rfl,run.subset c.zero,.zero,by simp⟩
  | @atom x a hx ha =>
    rcases hx with rfl | hx
    · exact ⟨W,a,0,run,Set.Subset.rfl,hw ha,.zero,by simp⟩
    · exact ⟨W,0,a • d x,run,Set.Subset.rfl,run.subset c.zero,.atom hx ha,by simp⟩
  | add _ _ ih ik =>
    obtain ⟨W₁,a,u,r₁,h₁,ha,hu,eu⟩ := ih run hw
    obtain ⟨W₂,b,v,r₂,h₂,hb,hv,ev⟩ := ik r₁ (hw.trans h₁)
    exact ⟨_,a+b,u+v,addStep r₂ c (h₂ ha) hb,(h₁.trans h₂).trans (Set.subset_insert ..),
      .inl rfl,.add hu hv,by rw [eu,ev,add_smul]; abel⟩

structure Differential (C : Set F) (d : F → V) : Prop where
  lin (a : F) : a ∈ C → ∀ x y, d (x+a*y) = d x + a • d y
  mul (x y : F) : d (x*y) = x • d y + y • d x

theorem Differential.quotient (D : Differential C d) {x y : F} (hy : y ≠ 0) (a : F) :
    a • d (x/y) = (a/y) • d x + (-(a/y*(x/y))) • d y := by
  have e : d x = (x/y) • d y + y • d (x/y) := by
    simpa [div_mul_cancel₀ x hy] using D.mul (x/y) y
  conv_rhs => lhs; rhs; rw [e]
  rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hy,neg_smul]
  abel

theorem reverse_accumulate (h : Run C S n T) (c : Coeffs C S) (D : Differential C d)
    (r : Run C S m U) (hTU : T ⊆ U) (b : Back d T U v) :
    ∃ (W : Set F) (l : ℕ), Run C S l W ∧ U ⊆ W ∧ l ≤ m + 2*n ∧ Back d S W v := by
  induction h generalizing m U with
  | start => exact ⟨_,_,r,Set.Subset.rfl,by omega,b⟩
  | @lin n T a x y _ ha hx hy ih =>
    obtain ⟨W,p,u,r',uw,hp,bu,e⟩ := b.collect c r Set.Subset.rfl
    have r1 : Run C S m (insert (a*p) W) := by simpa using r'.lin ha (r'.subset c.zero) hp
    have uw' := uw.trans (Set.subset_insert (a*p) W)
    have bv : Back d T (insert (a*p) W) v := by
      rw [e,D.lin _ ha,smul_add,smul_smul,mul_comm p a]
      exact .add (bu.mono Set.Subset.rfl uw')
        (.add (.atom hx (.inr hp)) (.atom hy (.inl rfl)))
    obtain ⟨Z,l,rZ,wz,hl,bz⟩ := ih r1 (fun _ h => uw' (hTU (.inr h))) bv
    exact ⟨Z,l,rZ,uw'.trans wz,by omega,bz⟩
  | @mul n T x y _ hx hy ih =>
    obtain ⟨W,p,u,r',uw,hp,bu,e⟩ := b.collect c r Set.Subset.rfl
    have h : T ⊆ W := fun _ h => uw (hTU (.inr h))
    have r1 := r'.mul hp (h hx)
    have r2 := r1.mul (.inr hp) (.inr (h hy))
    have uw' := (uw.trans (Set.subset_insert (p*x) W)).trans
      (Set.subset_insert (p*y) (insert (p*x) W))
    have bv : Back d T (insert (p*y) (insert (p*x) W)) v := by
      rw [e,D.mul,smul_add,smul_smul,smul_smul]
      exact .add (bu.mono Set.Subset.rfl uw')
        (.add (.atom hy (.inr (.inl rfl))) (.atom hx (.inl rfl)))
    obtain ⟨Z,l,rZ,wz,hl,bz⟩ := ih r2 (fun _ h => uw' (hTU (.inr h))) bv
    exact ⟨Z,l,rZ,uw'.trans wz,by omega,bz⟩
  | @div n T x y _ hx hy hn ih =>
    obtain ⟨W,p,u,r',uw,hp,bu,e⟩ := b.collect c r Set.Subset.rfl
    have r1 := r'.div hp (uw (hTU (.inr hy))) hn
    have r2 := r1.mul (.inl rfl) (.inr (uw (hTU (.inl rfl))))
    let W' := insert (p/y*(x/y)) (insert (p/y) W)
    have r3 : Run C S (m+1+1) (insert (-(p/y*(x/y))) W') := by
      simpa [W'] using r2.lin c.neg (r2.subset c.zero) (Set.mem_insert ..)
    have uw' : U ⊆ insert (-(p/y*(x/y))) W' :=
      fun _ h => .inr (.inr (.inr (uw h)))
    have bv : Back d T (insert (-(p/y*(x/y))) W') v := by
      rw [e,D.quotient hn]
      exact .add (bu.mono Set.Subset.rfl uw')
        (.add (.atom hx (.inr (.inr (.inl rfl)))) (.atom hy (.inl rfl)))
    obtain ⟨Z,l,rZ,wz,hl,bz⟩ := ih r3 (fun _ h => uw' (hTU (.inr h))) bv
    exact ⟨Z,l,rZ,uw'.trans wz,by omega,bz⟩

end Solve
end Circuit
end PrimeBounds
