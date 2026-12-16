import TensorFrontier.RectPlacement
import TensorFrontier.CoverBlocks

/-!
# Changing positions while keeping type labels fixed

The interpolation cost depends on the number of types that
actually occur. Pinning many positions can be affordable when
one side of a rectangle is much smaller than the other.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open MvPolynomial
variable {X Y F I A B : Type} [Field F] {s t d : ℕ}

open Inj.Cover
variable {T J E : Type} {N k : ℕ} {ρ : Motion X Y A}
  {l : Rearrange X Y → Equiv.Perm I} {r : Rearrange X Y → Equiv.Perm J}

theorem place_range [Fintype B] [Fintype I] [Fintype T] [DecidableEq T] [Infinite F]
    (t : B → T) (z : B ↪ I) (W : A → I → T → Poly F X Y)
    (n : Fintype.card I ≤ N) (b : (univ.image t).card ≤ k)
    (h : Built (still (pair ρ l) T) s (fun a => W a.1.1 a.1.2 a.2)) :
    Built ρ (assignment N k s) (fun i => placement t (W i)) := by
  let R := univ.image t
  let v : B → ↥R := fun i => ⟨t i,mem_image_of_mem _ (mem_univ i)⟩
  have w : Fintype.card ↥R ≤ k := by rw [Fintype.card_coe];exact b
  exact place_all (ρ := ρ) (τ := l) v z (fun a i j => W a i j.val) n w
    (h.reindex (σ := still (pair ρ l) ↥R) (fun a => (a.1,a.2.val)) (fun _ _ => rfl))

def embeddings (B : Type) (p : Equiv.Perm I) : Equiv.Perm (B ↪ I) where
  toFun := shift p
  invFun := shift p.symm
  left_inv := shift_cancel p
  right_inv := shift_cancel p.symm

theorem moved (p : Equiv.Perm I) (i : I) (x : B ↪ I) :
    p i ∈ Set.range (shift p x) ↔ i ∈ Set.range x := by
  constructor
  · rintro ⟨a,e⟩
    exact ⟨a,p.injective e⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,rfl⟩

theorem Built.retain {P : A → Poly F X Y} (h : Built ρ s P)
    (R : A → Prop) [DecidablePred R] (e : ∀ p i, R (ρ p i) ↔ R i) :
    Built ρ (3*(s+1)) (fun i => if R i then P i else 1) := by
  apply (h.guard (R := fun i => ¬ R i) 1 (fun p i => not_congr (e p i))).rewrite
  intro i
  by_cases a : R i <;> simp [a]

def Wired (l : Rearrange X Y → Equiv.Perm I) (r : Rearrange X Y → Equiv.Perm J)
    (Z : I → J → Poly F X Y) :=
  Built (fun p ij => (l p ij.1,r p ij.2)) 1 (Function.uncurry Z)

namespace Wired
variable {Z : I → J → Poly F X Y}

theorem exchange (h : Wired l r Z) : Wired r l (flip Z) :=
  Built.reindex h Prod.swap (fun _ _ => rfl)

theorem entry (h : Wired l r Z) (i : A → I) (j : A → J)
    (u : ∀ p a, i (ρ p a) = l p (i a))
    (v : ∀ p a, j (ρ p a) = r p (j a)) :
    Built ρ 1 (fun a => Z (i a) (j a)) :=
  Built.reindex h (fun a => (i a,j a)) (fun p a => Prod.ext (u p a).symm (v p a).symm)

def weight (N : ℕ) := 3*(bundle N 6+1)

theorem weighted [Fintype E] (h : Wired l r Z) (b : Fintype.card E ≤ N)
    (x : A → (B ↪ I)) (y : A → (E ↪ J)) (i : A → I) (D : A → Finset E)
    (u : ∀ p a, x (ρ p a) = shift (l p) (x a))
    (v : ∀ p a, y (ρ p a) = shift (r p) (y a))
    (w : ∀ p a, i (ρ p a) = l p (i a)) (d : ∀ p a, D (ρ p a) = D a) :
    Built ρ (weight N) (fun a => weights Z (x a) (y a) (i a) (D a)) := by
  have z := h.entry (ρ := still ρ E) (fun a => i a.1) (fun a => y a.1 a.2)
    (fun p a => w p a.1) (fun p a => by
      change y (ρ p a.1) a.2 = _
      rw [v]
      rfl)
  have c := (z.retain (fun a => a.2 ∈ D a.1) (fun p a => by
    change a.2 ∈ D (ρ p a.1) ↔ _
    rw [d])).prod b
  have f := c.guard (R := fun a => i a ∈ Set.range (x a)) 0
    (fun p a => by rw [u,w,moved])
  exact f.rewrite fun a => by rw [weights,map_zero]

end Wired

end TensorFrontier.Hom.Rectangular
