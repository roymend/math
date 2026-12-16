import PrimeBounds.Intervals

/-!
# From a linear network to a sum of low-rank cuts
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [Fintype N] [DecidableEq N]

open Solve.Flag
variable {J : Type} [LinearOrder J]
variable {L : Type} {d : ℕ}

variable (u : Strip N L d) (σ : J ≃ Fin d)
variable (w : List (Operand (FieldOf K N) N)) (cap : ℕ)

def outgoing (K : Type) [Field K] (i : N) (r : Row J L) : Over K N :=
  (frame (FieldOf K N) N)⁻¹ (first u r) i

def incoming (K : Type) [Field K] (i : N) (b : L) : Over K N :=
  (lift (mat K N) * frame (FieldOf K N) N) i (u.atBlock (Fin.last d) b)

theorem sees_initial (i : N) : Uses (front ∅) (outgoing (J:=J) u K i) := by
  intro r r' he
  simp only [outgoing,first,he (initial J) (by simp [front])]

variable [Fintype J]

theorem combine (H : J → L → L → Block K N) (x : N → FieldOf K N) (r : Row J L) :
    (∑ i, outgoing (J:=J) u K i * output (up K N) (moves H) (incoming u K)
      Finset.univ (jac x i)) r =
    core (selection H r) x Finset.univ (first u r) (last u r) := by
  rw [core,mul_assoc,Matrix.mul_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.mul_apply,Matrix.mul_apply]
    rfl

theorem ordered {U : Set (FieldOf K N)} {V : Set (N → FieldOf K N)}
    {C : Finset (Cut J)} (st : Strategy σ C) (hd : 0 < d)
    (hc : 0 < cap) (hu : cap < u.top.card * u.bot.card) (hw : w.length ≤ d*cap)
    {G : Finset (FieldOf K N × FieldOf K N)} (recip : Recipes (still K (Data N)) (start K (Data N)) U G)
    (app : Weighted (still K (Data N)) U w V)
    {x : N → FieldOf K N} (hx : Solves x) (hv : ∀ i, jac x i ∈ V) :
    Expansion (H:=Labels w G) C (word σ (Over K N) (L:=L)) := by
  obtain ⟨H,chain,off⟩ := choose_moves u σ w cap hc hu
  let W := groupSpace (up K N) (moves H) (incoming u K) C w G
  have hm : ∑ i, outgoing (J:=J) u K i * output (up K N) (moves H) (incoming u K)
      Finset.univ (jac x i) ∈ W := by
    refine W.sum_mem fun i _ => app.collect st ?_ ?_ hd hc hw off (hv i) (sees_initial u i)
    · exact stops _ _ _ _ _ _
    · exact prices _ _ _ _ _ _ σ st recip
  have eq : (∑ i, outgoing (J:=J) u K i * output (up K N) (moves H) (incoming u K)
      Finset.univ (jac x i)) = (-1 : Over K N)^d • word σ (Over K N) := by
    funext r
    rw [combine, (chain r).result hx]
    rfl
  rw [eq] at hm
  have ne : (-1 : Over K N)^d ≠ 0 := by simp
  apply fixed_uses (up K N) (moves H) (incoming u K) C w G
  simpa only [smul_smul,inv_mul_cancel₀ ne,one_smul] using W.smul_mem ((-1)^d)⁻¹ hm

end Solve
end Circuit
end PrimeBounds
