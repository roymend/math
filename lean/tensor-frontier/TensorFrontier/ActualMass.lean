/- Adapted from Wang, Cao, Li and Gao, MechMath/tensor-rank,
revision 021c79dad1d3eed98fb30111c1b64e96103529db,
OddCycleTarget/CliqueMass.lean. Apache-2.0.
Modified for TensorFrontier and the pinned OpenAI and Lemmata sources.
See THIRD_PARTY.md. -/
import TensorFrontier.MassLift
import TensorFrontier.Complete
import TensorFrontier.WireScore

/-!
# The quadratic mass test for all normalized spectral points

The complete-graph bound controls multisets of occupied sites.
Integer multiplicities and a floor approximation give the real version.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.GraphPrice

variable {n d : ℕ} {F : Type*} [Field F]


theorem group_natCast_le (F : Type*) [Field F] {I J : Type}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (p : I → J) (r : ℕ) :
    groupMulHom p (r : TensorClass.{0} I F) ≤ (r : TensorClass.{0} J F) := by
  rw [← ofRaw_diagonal_fin_eq_natCast I F, ← ofRaw_diagonal_fin_eq_natCast J F]
  change ofRaw ((Raw.diagonal I F (Fin r)).group p) ≤ ofRaw (Raw.diagonal J F (Fin r))
  calc
    _ ≤ ofRaw ((Raw.diagonal J F (Fin r)).group id) :=
      Raw.group_diagonal_restricts_of_comp id p (Fin r)
    _ = _ := ofRaw_eq_iff.mpr (Raw.group_id_equivalent _)

/-- An arbitrary grouping, with possibly empty or colliding fibers, cannot
increase asymptotic rank over the same field. -/
theorem group_asymptoticRank_le (F : Type*) [Field F] {I J : Type}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (p : I → J) (T : TensorClass.{0} I F) :
    asymptoticRank (groupMulHom p T) ≤ asymptoticRank T := by
  unfold SiteTensor.asymptoticRank
  apply ciInf_mono ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  intro k
  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
  rw [← map_pow]
  exact_mod_cast rank_le_of_le ((groupClass_mono p (le_rank (T ^ (k + 1)))).trans
    (group_natCast_le F p _))

private theorem group_wire (F : Type*) [Field F] {n m : ℕ} [NeZero n] [NeZero m]
    (p : Fin n → Fin m) (i j : Fin n) :
    groupMulHom p (wire F 2 i j) = wire F 2 (p i) (p j) := by
  have h : p ∘ ![i,j] = ![p i, p j] := by funext x; fin_cases x <;> rfl
  change ofRaw (((Raw.diagonal (Fin 2) F (Fin 2)).group ![i,j]).group p) = _
  rw [ofRaw_eq_iff.mpr (Raw.group_group_equivalent _ _ _), h]
  rfl


variable {m : ℕ} [NeZero m] (φ : Point F (Fin m))

theorem list_mass (n : ℕ) (hn : 2 ≤ n) (p : Fin n → Fin m) :
    2 * (∑ i, ∑ j, rawWireDistance φ 1 (p i) (p j)) ≤ (n:ℝ)^2 := by
  let _ : NeZero n := ⟨by omega⟩
  let X := groupMulHom p (clique F n 2)
  have hx : X = ∏ i, ∏ j ∈ Ioi i, wire F 2 (p i) (p j) := by
    simp only [X,clique,map_prod,group_wire]
  have nz : X ≠ 0 := by
    rw [hx]
    exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr
      fun j _ => wire_ne F (by decide) _ _
  have v : (φ.val X : ℝ) ≤ SiteTensor.asymptoticRank (clique F n 2) :=
    (spectral_value_le_asymptoticRank φ X).trans (group_asymptoticRank_le F p _)
  have b := (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (NNReal.coe_pos.mpr (spectral_value_pos φ nz)) v).trans (clique_bound F n hn)
  rw [hx,wire_sum φ (by decide : 0 < 2) Ioi p,Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num),mul_one] at b
  rw [ordered_sum_eq_twice_upper (fun i j : Fin n => rawWireDistance φ 1 (p i) (p j))
    (fun i => rawWireDistance_self φ 1 (by norm_num) (p i))
    (fun i j => rawWireDistance_symm φ 1 (p i) (p j))]
  linarith

/-- Zhou's quadratic mass bound in the normalization of binary wires. -/
theorem actual_mass (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2*(∑ i, ∑ j, w i * w j * rawWireDistance φ 1 i j) ≤ (∑ i, w i)^2 :=
  real_mass_of_placements _ (rawWireDistance_self φ 1 (by norm_num)) (list_mass φ) w hw

end TensorFrontier.GraphPrice
