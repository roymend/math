import TensorFrontier.ActualTests
import TensorFrontier.OddGrowth

/-!
# Upper bound in every odd format

Choose a maximizer for this particular tensor. Transporting all marks to
one common site bounds its exponent by every star cost. This avoids both
a capacity formula and an assumption that the worst tensor is attained.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.GraphPrice

variable {n d : ℕ} {F : Type*} [Field F]

open OAI.HyperbolicObstruction
open TensorFrontier.Sector TensorFrontier.Wire

variable [NeZero n] {X : Type} [MetricSpace X] (φ : Point F (Fin n))
omit [NeZero n] in
theorem star_cost {a : Fin n → ℕ} (T : ArrayTensor F (fun i => Fin (a i)))
    (hd : 2 ≤ d) (ha : ∀ i, a i ≤ d) (P : SpectralPlacementPrices F X)
    (p : Fin n → X) (hP : P.price (body T) p = T.exponent d * Real.logb 2 d) :
    Star p (T.exponent d) := by
  intro y
  have hn : 0 < Real.logb 2 d := Real.logb_pos (by norm_num) (by exact_mod_cast hd)
  apply le_of_mul_le_mul_right _ hn
  rw [← hP,sum_mul]
  have hu := P.transport (body T) p (fun _ => y)
  rw [P.collapsed,dist_zero_right,Real.norm_eq_abs] at hu
  refine (le_abs_self _).trans (hu.trans (sum_le_sum fun i _ => ?_))
  rw [show Fintype.card ((body T).Leg i) = a i from Fintype.card_fin _]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  rcases Nat.eq_zero_or_pos (a i) with e|e
  · simpa [e] using hn.le
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast e) (by exact_mod_cast ha i)

theorem exponent_star [Nontrivial (Fin n)] {a : Fin n → ℕ}
    (T : ArrayTensor F (fun i => Fin (a i))) (hd : 2 ≤ d) (ha : ∀ i, a i ≤ d)
    (ht : ∃ x, T x ≠ 0) :
    ∃ (X : Type) (_ : MetricSpace X) (p : Fin n → X),
      CAT0 X ∧ Tests p ∧ Star p (T.exponent d) := by
  obtain ⟨ψ,hψ⟩ := spectral_value T hd ht
  obtain ⟨Y,mY,Q,p,hY,hp,hprice⟩ := placement ψ
  let := mY
  refine ⟨Y,mY,p,arc_length hY,actual_tests ψ Q p hY hp (hprice (bit F)),
    star_cost T hd ha Q p ?_⟩
  have H := hprice (body T) id
  rw [Function.comp_id,rawLogPrice,one_mul,ofRaw_eq_iff.mpr (Raw.group_id_equivalent _),hψ] at H
  exact H

end TensorFrontier.GraphPrice

namespace TensorFrontier.Wire
open GraphPrice
variable {F : Type*} [Field F] {m : ℕ} {c L ε : ℝ}

theorem sigma_upper (b : Budget m c L ε) :
    (m:ℝ)*(sigma F (2*m+1)-m) ≤ 5/16+ε := by
  have hm : 0 < (m:ℝ) := by linarith [b.large]
  have hn : 0 < m := by exact_mod_cast hm
  have upper : sigma F (2*m+1) ≤ (5/16+ε)/(m:ℝ) + m := by
    rw [show 2*m+1 = m+(m+1) by omega]
    let _ : NeZero (m+(m+1)) := ⟨by omega⟩
    let _ : Nontrivial (Fin (m+(m+1))) := ⟨⟨0,⟨1,by omega⟩,by simp⟩⟩
    apply csSup_le
    · exact ⟨_,2,fun _ => 1,fun _ => 1,le_rfl,fun _ => Nat.one_le_of_lt (Nat.zero_lt_succ 1),
        ⟨fun _ => 0,one_ne_zero⟩,rfl⟩
    rintro _ ⟨d,a,T,hd,ha,ht,rfl⟩
    obtain ⟨X,mX,p,hX,tests,star⟩ := exponent_star T hd ha ht
    rw [← sub_le_iff_le_add,le_div_iff₀ hm,mul_comm]
    exact geometric_upper b hX tests star
  rwa [← sub_le_iff_le_add,le_div_iff₀ hm,mul_comm] at upper

/-- The threshold depends only on the requested error, over all fields. -/
theorem uniform_upper (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (F : Type*) [Field F],
      (m:ℝ)*(sigma F (2*m+1)-m) ≤ 5/16+ε := by
  obtain ⟨M,hM⟩ := choose_budget hε
  refine ⟨M,fun m hm F _ => ?_⟩
  obtain ⟨c,L,b⟩ := hM m hm
  exact sigma_upper b

end TensorFrontier.Wire
