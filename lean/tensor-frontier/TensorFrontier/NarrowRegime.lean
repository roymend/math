import TensorFrontier.TagPolynomial
import TensorFrontier.InjectColors
import TensorFrontier.SmallSide

/-! # Cancellation when a side nearly fills the host -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)
open MvPolynomial
variable {K T : Type} [Field K] [Fintype T] {G : T → Pattern} {k : ℕ}


def matrixTags (X : Fin D.extra → Fin D.extra → K) (p : D.Tags) := X p.1.2 p.2.2

theorem auxiliary {P : Pattern} (x : P.V → D.Base) (X : Fin D.extra → Fin D.extra → K) :
    eval (D.matrixTags X) (D.tagSum K x) = P.hom X := by
  rw [tagSum,map_sum,Pattern.hom,← Fintype.sum_prod_type']
  rw [← (Equiv.sumArrowEquivProdArrow P.L P.R (Fin D.extra)).sum_comp]
  apply sum_congr rfl
  intro z _
  simp only [tagProduct,map_prod,eval_X]
  rfl

def counts (H : Finset (D.Pool G k)) (i : T) : ℕ :=
  ∑ p ∈ H with p.1 = i, D.mult p

theorem by_pattern (c : T → K) (H : Finset (D.Pool G k))
    (X : Fin D.extra → Fin D.extra → K) :
    eval (D.matrixTags X) (∑ z ∈ H, D.contribution c z) =
      combination G (fun i => c i * (D.counts H i : K)) X := by
  rw [map_sum,combination,← H.sum_fiberwise Sigma.fst]
  apply sum_congr rfl
  intro i _
  rw [counts,Nat.cast_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [contribution,map_mul,eval_C,D.auxiliary]
  simp only [(mem_filter.mp hz).2]

theorem narrow_live [CharZero K] (c : T → K) (hc : ∀ j, c j ≠ 0)
    {i : T} {B b t : ℕ} (hG : Reduced G) (he : Eligible D.S (G i) B)
    (bound : ∀ j, Eligible D.S (G j) B → min (G j).l (G j).r ≤ b)
    (size : Fintype.card T * D.extra^b ≤ 2^t)
    (room : Moments.cost t 0 + (b+1) ≤ D.extra)
    (ho : 0 < D.ordinary) (hs : 0 < D.serial) :
    ∃ k ≤ B, ∃ w, D.live G c k w := by
  obtain ⟨a,r,hk,flow⟩ := he
  obtain ⟨p⟩ := D.event_of_flow flow ho hs
  let k := steps a
  let u : D.Pool G k := ⟨i,p⟩
  let W := D.history u
  let y := D.assignment u
  let H := D.fiber G k W y
  let f (j : T) := c j * (D.counts H j : K)
  have pos : 0 < D.counts H i := by
    have hu : u ∈ H := (D.mem_fiber _ _ _).mpr ⟨rfl,rfl⟩
    exact (D.mult_pos u).trans_le (single_le_sum (f := D.mult)
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hu,rfl⟩))
  have ne : ∃ j, f j ≠ 0 := ⟨i,mul_ne_zero (hc i) (Nat.cast_ne_zero.mpr pos.ne')⟩
  have small (j : T) (hj : f j ≠ 0) : min (G j).l (G j).r ≤ b := by
    have e : (H.filter fun p => p.1 = j).Nonempty := by
      by_contra h
      exact hj (by simp [f,counts,not_nonempty_iff_eq_empty.mp h])
    obtain ⟨v,hv⟩ := e
    have eq : v.1 = j := (mem_filter.mp hv).2
    exact bound j (eq ▸ D.eligible v hk)
  obtain ⟨X,hX⟩ := small_side_support hG ne small size room
  refine ⟨k,hk,W,y,fun h => hX ?_⟩
  change (∑ p ∈ H, D.contribution c p) = 0 at h
  exact (D.by_pattern c H X).symm.trans (by rw [h,map_zero])

end Kit
end TensorFrontier.Hom
