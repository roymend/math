import TensorFrontier.RectBundles
import TensorFrontier.TypeInjection

/-!
# Equivariant interpolation of a type placement

The same grid and the same coefficients work for every branch
of the outer sum. We obtain them by using distinct formal variables
for the entries of the weight matrix.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open MvPolynomial
variable {X Y F I A B : Type} [Field F] {s t d : ℕ}

open Inj.Cover
variable {T : Type} [Fintype I] [Fintype B] [Fintype T] [Infinite F]

theorem shared_grid (t : B → T) (z : B ↪ I) :
    ∃ (y : Grid (Option T) (Fintype.card I) → Option T → F)
      (a : Grid (Option T) (Fintype.card I) → F), ∀ W : I → T → Poly F X Y,
      placement t W = ∑ u, layer (blank W) (y u) * C (a u) := by
  let Z (i : I) (j : T) : MvPolynomial (I × T) F := MvPolynomial.X (i,j)
  obtain ⟨y,a,h⟩ := place_grid t Z z
  refine ⟨y,a,fun W => ?_⟩
  let φ := aeval (R := F) (Function.uncurry W)
  have b (i j) : φ (blank Z i j) = blank W i j := by
    cases j <;> simp [blank,Z,φ]
  have v := congrArg φ h
  simp only [placement,layer,map_sum,map_mul,map_prod,b] at v
  simpa [placement,layer,φ,Z] using v

def assignment (N k s : ℕ) :=
  bundle ((N+1)^(k+1)) (times (bundle N (bundle (k+1) (times (3*(s+1)) 1))) 1)

variable {ρ : Motion X Y A} {τ : Rearrange X Y → Equiv.Perm I} {N k : ℕ}

theorem place_all (t : B → T) (z : B ↪ I) (W : A → I → T → Poly F X Y)
    (n : Fintype.card I ≤ N) (b : Fintype.card T ≤ k)
    (h : Built (still (pair ρ τ) T) s (fun a => W a.1.1 a.1.2 a.2)) :
    Built ρ (assignment N k s) (fun i => placement t (W i)) := by
  obtain ⟨y,c,same⟩ := shared_grid (F := F) (X := X) (Y := Y) t z
  let G := Grid (Option T) (Fintype.card I)
  let σ := still (pair (still ρ G) τ) (Option T)
  let q (r : ((A × G) × I) × Option T) := r.2.map (fun i => ((r.1.1.1,r.1.2),i))
  have l : Built σ (3*(s+1)) (fun r => blank (W r.1.1.1) r.1.2 r.2) := by
    have e := h.optional (σ := σ) 1 q (by
      rintro p ⟨a,(_|i)⟩ <;> rfl)
    apply e.rewrite
    rintro ⟨a,(_|i)⟩
    · exact map_one _
    rfl
  have r := Built.coeff (ρ := σ) (fun a => y a.1.1.2 a.2) (fun _ _ => rfl)
  have ct : Fintype.card (Option T) ≤ k+1 := by simpa using Nat.succ_le_succ b
  have gi : Fintype.card G ≤ (N+1)^(k+1) := by
    unfold G Grid
    rw [Fintype.card_fun,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ n) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) ct)
  have scale := Built.coeff (ρ := still ρ G) (fun a => c a.2) (fun _ _ => rfl)
  have u := ((((l.mul r).sum ct).prod n).mul scale).sum gi
  exact u.rewrite fun i => (same (W i)).symm

end TensorFrontier.Hom.Rectangular
