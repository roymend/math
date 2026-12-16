import TensorFrontier.ActualMass
import TensorFrontier.FootTest

/-!
# The local tests of a normalized spectral placement

A normalized point puts price at most one on each shared bit.
The bound holds even if the marks are repeated or have equal locations.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.GraphPrice

variable {n d : ℕ} {F : Type*} [Field F]

open OAI.HyperbolicObstruction
open TensorFrontier.Sector TensorFrontier.Wire

variable [NeZero n] {X : Type} [MetricSpace X] (φ : Point F (Fin n))

theorem bit_le (p : Fin 3 → Fin n) :
    rawLogPrice φ 1 ((bit F).group p) ≤ 1 := by
  let v := φ.val (ofRaw ((bit F).group p))
  have h : v ≤ 2 := by
    have h' := φ.property.2.2.2.2 _ _ (group_natCast_le F p 2)
    have hv := map_natCast (normalizedSpectrum.toRingHom φ) 2
    change φ.val (2 : TensorClass.{0} (Fin n) F) = 2 at hv
    rw [← ofRaw_diagonal_fin_eq_natCast (Fin 3) F 2] at h'
    simp only [Nat.cast_ofNat,hv] at h'
    exact h'
  rw [rawLogPrice,one_mul]
  change Real.logb 2 (v:ℝ) ≤ 1
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ v from v.coe_nonneg) with e|e
  · simp [← e]
  have t := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) e
    (show (v:ℝ) ≤ 2 by exact_mod_cast h)
  rwa [Real.logb_self_eq_one (by norm_num)] at t

theorem triple_mass (p : Fin n → X)
    (hd : ∀ i j, dist (p i) (p j) = rawWireDistance φ 1 i j) (i j k : Fin n) :
    Mass (dist (p i) (p j)) (dist (p k) (p i)) (dist (p k) (p j)) := by
  intro A B C hA hB hC
  let v : Fin 3 → Fin n := ![i,j,k]
  let w : Fin 3 → ℝ := ![A,B,C]
  have hw : ∀ u, 0 ≤ w u := by intro u; fin_cases u <;> simp [w,hA,hB,hC]
  have h := real_mass_of_placements (fun u v' => dist (p (v u)) (p (v v')))
    (fun _ => dist_self _) (fun N hN f => by
      simp only [hd]; exact list_mass φ N hN (v ∘ f)) w hw
  simp [Fin.sum_univ_succ,v,w] at h
  rw [dist_comm (p j) (p i),dist_comm (p i) (p k),dist_comm (p j) (p k)] at h
  linarith only [h]

theorem actual_tests (P : SpectralPlacementPrices F X) (p : Fin n → X)
    (hX : CATZero X) (hd : ∀ i j, dist (p i) (p j) = rawWireDistance φ 1 i j)
    (hp : ∀ q : Fin 3 → Fin n, P.price (bit F) (p ∘ q) = rawLogPrice φ 1 ((bit F).group q)) :
    Tests p := by
  refine ⟨?_,triple_mass φ p hd,?_⟩
  · rw [sum_comm]
    simp only [hd]
    simpa using actual_mass φ (fun _ => 1) (by simp)
  · have hbit (i j k) : tri P (p i) (p j) (p k) ≤ 1 := by
      have he : ![p i,p j,p k] = p ∘ ![i,j,k] := by funext t;fin_cases t <;> rfl
      unfold tri
      rw [he,hp]
      exact bit_le φ _
    intro i j k g s hs hs' hR hm
    exact foot P hX g hs hs' hR hm (hbit i j k) (hbit j i k)

end TensorFrontier.GraphPrice
