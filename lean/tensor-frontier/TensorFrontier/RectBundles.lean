import TensorFrontier.RectBuilding

/-! # Equivariant sums, products and choice of a constant -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open Tree MvPolynomial
variable {X Y F I A B : Type} [Field F] {s t d : ℕ}

def bundle (N s : ℕ) := (N+1)*(s+1)

def times (s t : ℕ) := 1+2*(3*(s+t)+1)

namespace Built
variable {ρ : Motion X Y A} {σ : Motion X Y B} {P Q : A → Poly F X Y}

theorem optional (a : Built ρ s P) (c : F)
    (f : B → Option A) (e : ∀ p b, f (σ p b) = (f b).map (ρ p)) :
    Built σ (3*(s+1)) (fun b => (f b).elim (C c) P) := by
  obtain ⟨v,h,w,u⟩ := a.pad (Nat.le_add_right s 1)
  obtain ⟨l,t,y,z⟩ := (constant (trivialMotion X Y Unit) c).pad (Nat.le_add_left 1 s)
  refine ⟨s+1,by omega,fun b => (f b).elim (l ()) v,fun b => ?_,fun b => ?_,fun p b => ?_⟩
  all_goals dsimp only
  · cases f b with
    | none => exact (t ()).mono (by omega)
    | some i => exact (h i).mono (by omega)
  · cases f b with
    | none => exact y ()
    | some i => exact w i
  · rw [e]
    cases f b with
    | none => exact z p ()
    | some i => exact u p i

theorem guard {R : A → Prop} [DecidablePred R] (a : Built ρ s P) (c : F)
    (e : ∀ p i, R (ρ p i) ↔ R i) :
    Built ρ (3*(s+1)) (fun i => if R i then C c else P i) := by
  have t := a.optional (σ := ρ) c (fun i => if R i then none else some i)
    (fun p i => by simp [e];split <;> rfl)
  exact t.rewrite fun i => by split <;> rfl

variable [Fintype I] {τ : Rearrange X Y → Equiv.Perm I} {N : ℕ}
  {W : A × I → Poly F X Y}

theorem aggregate (a : Built (pair ρ τ) s W) (n : Fintype.card I ≤ N) (o : Bool) :
    Built ρ (bundle N s)
      (fun i => join o (univ.val.map fun j => W (i,j))) := by
  obtain ⟨d,l,v,c,w,e⟩ := a
  let kids (i : A) := univ.val.map fun j => v (i,j)
  have m : bundle N s = N * (s+1) + (s+1) := by simp [bundle,add_mul]
  refine ⟨d+1,by rw [m];omega,fun i => fork o (kids i),fun i => ?_,fun i => ?_,
    fun p i => ?_⟩
  · have h (x) (hx : x ∈ kids i) : Fits x s := by
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx
      exact c _
    refine (fits_fork _ _ h).mono ?_
    have t : (kids i).card ≤ N := by unfold kids;rw [Multiset.card_map];exact n
    rw [m]
    have := Nat.mul_le_mul_right (s+1) t
    omega
  · simp only [fold_fork,kids,Multiset.map_map]
    exact congrArg (join o) (Multiset.map_congr rfl fun j _ => w (i,j))
  simp only [subst_fork,kids,Multiset.map_map]
  apply congrArg (fork o)
  calc
    _ = ((univ : Finset I).val.map (τ p)).map (fun j => v (ρ p i,j)) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl (fun j _ => e p (i,j))
    _ = _ := by rw [Multiset.map_univ_val_equiv]

theorem sum (a : Built (pair ρ τ) s W) (n : Fintype.card I ≤ N) :
    Built ρ (bundle N s) (fun i => ∑ j, W (i,j)) := a.aggregate n false

theorem prod (a : Built (pair ρ τ) s W) (n : Fintype.card I ≤ N) :
    Built ρ (bundle N s) (fun i => ∏ j, W (i,j)) := a.aggregate n true

end Built

end TensorFrontier.Hom.Rectangular
