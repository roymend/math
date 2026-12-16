import TensorFrontier.RectCompilation

/-!
# Families of expressions with equivariant parameters

One expression per parameter is sufficient. A variable permutation
may change the parameter. For an invariant expression the resulting
circuit is rigid.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open Tree MvPolynomial
variable {X Y F I A B : Type} [Field F] {s t d : ℕ}

abbrev Motion (X Y A : Type) := Rearrange X Y → A → A

def trivialMotion (X Y A : Type) : Motion X Y A := fun _ a => a

def pair (ρ : Motion X Y A) (τ : Rearrange X Y → Equiv.Perm I) :
    Motion X Y (A × I) := fun p a => (ρ p a.1,τ p a.2)

def still (ρ : Motion X Y A) (I : Type) : Motion X Y (A × I) :=
  pair ρ (fun _ => 1)

def Built (ρ : Motion X Y A) (s : ℕ) (P : A → Poly F X Y) :=
  ∃ d ≤ s, ∃ v : A → Layer (Label F X Y) d,
    (∀ a, Fits (v a) s) ∧ (∀ a, fold leaf (v a) = P a) ∧
    ∀ p a, subst (change p) (v a) = v (ρ p a)

namespace Built
variable {ρ : Motion X Y A} {σ : Motion X Y B} {P Q : A → Poly F X Y}

theorem mono (h : Built ρ s P) (e : s ≤ t) : Built ρ t P := by
  obtain ⟨d,l,v,c,w,a⟩ := h
  exact ⟨d,l.trans e,v,fun i => (c i).mono e,w,a⟩

theorem reindex (h : Built ρ s P) (f : B → A)
    (e : ∀ p b, ρ p (f b) = f (σ p b)) : Built σ s (fun b => P (f b)) := by
  obtain ⟨d,l,v,c,w,a⟩ := h
  exact ⟨d,l,fun b => v (f b),fun b => c _,fun b => w _,fun p b => by rw [a,e]⟩

theorem rewrite (h : Built ρ s P) (e : ∀ a, P a = Q a) : Built ρ s Q :=
  funext e ▸ h

theorem atom (f : A → Label F X Y) (e : ∀ p a, change p (f a) = f (ρ p a)) :
    Built ρ 1 (fun a => leaf (f a)) :=
  ⟨0,by decide,fun a => tip (f a),fun _ => fits_tip _,fun _ => rfl,
    fun p a => congrArg tip (e p a)⟩

theorem coeff (f : A → F) (e : ∀ p a, f (ρ p a) = f a) :
    Built ρ 1 (fun a => C (f a)) :=
  atom (fun a => .inl (f a)) (fun p a => congrArg Sum.inl (e p a).symm)

theorem constant (ρ : Motion X Y A) (c : F) : Built ρ 1 (fun _ => C c) :=
  coeff _ fun _ _ => rfl

theorem pad (h : Built ρ s P) (e : s ≤ t) :
    ∃ v : A → Layer (Label F X Y) t,
      (∀ a, Fits (v a) (s+2*t)) ∧ (∀ a, fold leaf (v a) = P a) ∧
      ∀ p a, subst (change p) (v a) = v (ρ p a) := by
  obtain ⟨d,l,v,c,w,a⟩ := h
  have dt := l.trans e
  clear e
  induction t, dt using Nat.le_induction with
  | base => exact ⟨v,fun i => (c i).mono (by omega),w,a⟩
  | succ n _ ih =>
    obtain ⟨u,b,f,g⟩ := ih
    refine ⟨fun i => fork false {u i},fun i => ?_,fun i => ?_,fun p i => ?_⟩
    · exact (fits_fork _ _ (by simpa using b i : ∀ z ∈ ({u i} : Multiset _),
        Fits z (s+2*n))).mono (by simp;omega)
    · simp [fold_fork,join,f]
    · simp [subst_fork,g]

theorem mul (a : Built ρ s P) (b : Built ρ t Q) :
    Built ρ (1+2*(3*(s+t)+1)) (fun i => P i * Q i) := by
  obtain ⟨v,c,w,e⟩ := a.pad (Nat.le_add_right s t)
  obtain ⟨u,l,f,g⟩ := b.pad (Nat.le_add_left t s)
  refine ⟨s+t+1,by omega,fun i => fork true {v i,u i},fun i => ?_,
    fun i => ?_,fun p i => ?_⟩
  · have h (z) (hz : z ∈ ({v i,u i} : Multiset _)) : Fits z (3*(s+t)) := by
      simp at hz
      rcases hz with rfl|rfl
      · exact (c i).mono (by omega)
      exact (l i).mono (by omega)
    exact (fits_fork _ _ h).mono (by simp)
  · simp [fold_fork,join,w,f]
  · simp [subst_fork,e,g]

theorem realize {u : Poly F X Y} (h : Built (trivialMotion X Y Unit) s (fun _ => u)) :
    ∃ D : Circuit F X Y, D.val D.root = u ∧ D.Rigid ∧ D.size ≤ s+s*s := by
  obtain ⟨d,_,v,c,w,a⟩ := h
  obtain ⟨D,t,r,b⟩ := circuit (c ()) (fun p => a p ())
  exact ⟨D,t.trans (w ()),r,b⟩

end Built

end TensorFrontier.Hom.Rectangular
