import TensorFrontier.RectWidth

/-!
# Polynomial orbit bounds measured separately on the two sides

A row permutation keeps every column fixed and vice versa.
For the nonrigid version a choice of extensions suffices.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular
variable {I X Y F : Type} [Field F] {s t : ℕ}

namespace Circuit
variable (D : Circuit F X Y)

def Sides [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (s t : ℕ) :=
  ∃ e : Rearrange X Y → Equiv.Perm D.G, (∀ p, D.Extends p (e p)) ∧
    (∀ g, (univ.image (fun a => e (a,1) g)).card ≤ s) ∧
    (∀ g, (univ.image (fun b => e (1,b) g)).card ≤ t)

theorem Orbits.cover [Fintype X] [Fintype Y] {D : Circuit F X Y}
    (a : D.Orbits s) :
    ∃ e : Rearrange X Y → Equiv.Perm D.G, (∀ p, D.Extends p (e p)) ∧
      ∀ g, ∃ T : Finset D.G, T.card ≤ s ∧ ∀ p, e p g ∈ T := by
  obtain ⟨e,h,w⟩ := a
  exact ⟨e,h,fun g => ⟨_,w g,fun p => mem_image_of_mem _ (mem_univ p)⟩⟩

theorem Orbits.sides [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {D : Circuit F X Y}
    (a : D.Orbits s) : D.Sides s s := by
  obtain ⟨e,h,w⟩ := a.cover
  choose T b t using w
  refine ⟨e,h,fun g => (card_le_card ?_).trans (b g),fun g => (card_le_card ?_).trans (b g)⟩
  · intro y hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hy
    exact t g (p,1)
  intro y hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hy
  exact t g (1,p)

variable {n m : ℕ} {D : Circuit F (Fin n) (Fin m)}
  [CharZero F] {e : Moves n m → Equiv.Perm D.G}

theorem partial_orbit (h : ∀ p, D.Extends p (e p)) (g : D.G)
    {k : ℕ} (A : Sym.Action k (Value n m F))
    (q : Equiv.Perm (Fin k) → Moves n m)
    (w : ∀ π, A.move π = move (q (π false)))
    (b : (univ.image fun p => e (q p) g).card ≤ s) :
    (A.bag.orbit ∅ (D.kids g)).card ≤ s := by
  let f := fun p => D.kids (e (q p) g)
  have c : (A.bag.orbit ∅ (D.kids g)) ⊆ univ.image f := by
    intro y hy
    obtain ⟨π,_,rfl⟩ := Sym.Action.mem_orbit.mp hy
    refine mem_image.mpr ⟨π false,mem_univ _,?_⟩
    unfold f
    rw [kids_move (h _),← w]
    rfl
  have a : univ.image f = (univ.image fun p => e (q p) g).image D.kids := by
    rw [image_image];rfl
  rw [a] at c
  exact (card_le_card c).trans (card_image_le.trans b)

theorem Sides.bags (h : D.Sides s t) (g : D.G) :
    ((rows n m F).bag.orbit ∅ (D.kids g)).card ≤ s ∧
    ((cols n m F).bag.orbit ∅ (D.kids g)).card ≤ t := by
  obtain ⟨e,a,l,r⟩ := h
  exact ⟨partial_orbit a g _ (fun p => (p,1)) (fun _ => rfl) (l g),
    partial_orbit a g _ (fun p => (1,p)) (fun _ => rfl) (r g)⟩

theorem Sides.fixed (h : D.Sides s t) (p : Moves n m) :
    move p (D.value D.root) = D.value D.root := by
  obtain ⟨e,a,_⟩ := h
  rw [← value_move (a p),(a p).1]

end Circuit

variable {n m : I → ℕ}

def Separate (P : Family (F := F) n m) :=
  ∃ s, Moderate s ∧ ∀ i, ∃ D : Circuit F (Fin (n i)) (Fin (m i)),
    D.val D.root = P i ∧ D.Sides (s (n i)) (s (m i))

def SeparateRigid (P : Family (F := F) n m) :=
  ∃ s, Moderate s ∧ ∀ i, ∃ D : Circuit F (Fin (n i)) (Fin (m i)),
    D.val D.root = P i ∧ D.Rigid ∧ D.Sides (s (n i)) (s (m i))

theorem SeparateRigid.forget {P : Family (F := F) n m} (h : SeparateRigid P) :
    Separate P := by
  obtain ⟨s,g,w⟩ := h
  refine ⟨s,g,fun i => ?_⟩
  obtain ⟨D,t,_,a⟩ := w i
  exact ⟨D,t,a⟩

theorem Moderate.side {s} (h : Moderate s) :
    ∃ b N, Ready b N ∧ ∀ n ≥ N, s n ≤ n^b := by
  obtain ⟨k,e⟩ := h
  obtain ⟨N,u⟩ := ready (2*k)
  refine ⟨_,N+2,fun n a => u n (by omega),fun n a => ?_⟩
  have t : 2*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  rw [pow_mul,pow_two]
  exact (e n).trans (Nat.pow_le_pow_left (by omega) _)

end TensorFrontier.Hom.Rectangular
