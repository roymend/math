import TensorFrontier.LogScales

/-!
# Uniform lower bound for arbitrary support of size at least qᴴ

The support loss is 3k times the logarithm of one box unit. Choosing
a large fixed number of units before q goes to infinity absorbs this
loss. The remaining square-root error is lower order.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]
open Placement
variable {a : Fin k → ℕ} {γ b H' C₀ : ℝ}

theorem room_for_loss (k : ℕ) (hg : 0 < γ) (gap : b < γ*H') :
    ∃ L : ℕ, 0 < L ∧ 0 < (γ*H'-b)*L-γ*3*k := by
  have h : 0 < γ*H'-b := by linarith
  obtain ⟨L,he⟩ := exists_nat_gt (γ*3*k/(γ*H'-b))
  have hp : (0:ℝ) < L := lt_of_le_of_lt (by positivity) he
  exact ⟨L,by exact_mod_cast hp,sub_pos.mpr ((div_lt_iff₀ h).mp he |>.trans_eq (mul_comm ..))⟩

theorem incompatible {B : ℕ}
    (ht : 2 ≤ t) (low : (t^W)^L ≤ q)
    (hg : 0 < γ) (gap : b < γ*H') (hb : 0 ≤ b)
    (support : (q:ℝ)^H' ≤ ↑((t^W)^(B+3*k) : ℕ)) (small : (s:ℝ) ≤ (q:ℝ)^b)
    (price : γ * B * W * lg t ≤ lg (2*s+1) + C₀ * Real.sqrt (lg t))
    (big : 2 + C₀ * Real.sqrt (lg t) < ((γ*H'-b)*L-γ*3*k)*W*lg t) : False := by
  have pos : 0 < t := by omega
  have hq : 0 < q := lt_of_lt_of_le (by positivity) low
  have scale := log_mono (by positivity) low
  rw [log_power,log_power] at scale
  have density := mul_le_mul_of_nonneg_left (support_size hq support) hg.le
  have weight := mul_le_mul_of_nonneg_left scale (sub_nonneg.mpr gap.le)
  linarith only [density,weight,small_size hq hb small,price,big]

theorem lower (input : State.EuclideanInput F) (hr : 2 ≤ r) (hk : r ≤ k)
    (hg : 0 < γ) (rate : 8*(blocks k r:ℝ)*γ^2 < 1) (gap : b < γ*H') (hb : 0 ≤ b) :
    ∃ N, ∀ q ≥ N, ∀ w : Word k q → AlgebraicClosure F,
      (q:ℝ)^H' ≤ (support w).card → ∀ s : ℕ, (s:ℝ) ≤ (q:ℝ)^b → ¬Budget r s w := by
  obtain ⟨L,hl,margin⟩ := room_for_loss k hg gap
  obtain ⟨C,price⟩ := uniform input hr hk hg rate L
  let W := multiplier k L
  have hw : 0 < W := multiplier_pos _ _
  obtain ⟨M,hM⟩ := large_log (C := C) (mul_pos margin (Nat.cast_pos.mpr hw))
  obtain ⟨N,hN⟩ := scales k L W M hl hw
  refine ⟨N,?_⟩
  intro q hq w density s hs budget
  obtain ⟨t,hu,ht,lo,hi,big,room⟩ := hN q hq
  have : 0 < t := by omega
  have hp : 0 < q := lt_of_lt_of_le (by positivity) lo
  have positive : 0 < (support w).card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) density)
  obtain ⟨a,ha,le,cover⟩ := boxes (card_pos.mp positive) big hi room
  exact incompatible ht lo hg gap hb (density.trans (Nat.cast_le.mpr le)) hs
    (price a ha ht cover budget) (hM t hu)


end TensorFrontier.Robust
