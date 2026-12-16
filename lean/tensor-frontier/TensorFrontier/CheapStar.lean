import TensorFrontier.CostExtension

/-!
# A star of cost at most the worst-format exponent

The auxiliary label can be placed anywhere. It contributes to
normalization but carries no incident wire. The enlarged space is
allowed to depend on the old configuration.
-/
noncomputable section
open Finset OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped BigOperators NNReal Classical
namespace TensorFrontier.Format
open GraphPrice
variable {n d m : ℕ} {F : Type*} [Field F]
open OAI.HyperbolicObstruction

theorem preserve {J : Type} [Fintype J] [Nonempty J] (φ : Point F J)
    (ψ : Point F (Option J)) (hold : ∀ X, logPoint ψ (embedOldProduct X) = logPoint φ X)
    (c : ℝ) (i j : J) :
    rawWireDistance ψ c (some i) (some j) = rawWireDistance φ c i j := by
  have e : some ∘ ![i,j] = ![some i,some j] := by funext t;fin_cases t <;> rfl
  unfold rawWireDistance
  rw [← e]
  apply rawLogPrice_group_some_comp φ ψ c c
  intro T _
  have h := group_some_logPrice_of_old_logPoint φ ψ hold T
  simp only [rawLogPrice,one_mul] at h
  rw [rawLogPrice,ofRaw_embedOld_eq_group_some,h,rawLogPrice]

variable [NeZero n] [Nontrivial (Fin n)] {X : Type} [MetricSpace X]

theorem cheap_star (P : SpectralPlacementPrices F X) (p : Old n → X)
    (hne : ∃ i j, 0 < dist (p i) (p j)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (q : Old n → Y) (z : Y),
      CATZero Y ∧ (∀ i j, dist (q i) (q j) = dist (p i) (p j)) ∧
      ∑ i : Fin n, dist z (q (some i)) ≤
        P.price (Raw.diagonal (Old n) F (Fin 2)) p * sigma F n := by
  let T := Raw.diagonal (Old n) F (Fin 2)
  rcases P.zero_or_common_group_price p with zero | ⟨φ,c,hc,hprice⟩
  · obtain ⟨i,j,hij⟩ := hne
    have h : P.price T p = 0 := zero T id
    exact (hij.not_ge ((P.dist_le_diagonal p i j).trans_eq h)).elim
  have hn : P.price T p = c := by
    have h := hprice T id
    rw [Function.comp_id,rawLogPrice,ofRaw_eq_iff.mpr (Raw.group_id_equivalent _)] at h
    unfold T at h
    rw [ofRaw_diagonal_fin_eq_natCast,Nat.cast_ofNat,
      show φ.val 2 = 2 from map_ofNat (normalizedSpectrum.toRingHom φ) 2] at h
    simpa [Real.logb_self_eq_one] using h
  obtain ⟨ψ,hold,hstar⟩ := extension φ _ _ (sigma_nonneg F n) (supply_bound φ)
  obtain ⟨Y,mY,Q,u,_,hg,hd,_⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic ψ c hc.le
  let := mY
  refine ⟨Y,mY,u ∘ some,u none,Q.catZero hg,?_,?_⟩
  · intro i j
    simp only [Function.comp_apply,hd,preserve φ ψ hold]
    exact (hprice (Raw.diagonal (Fin 2) F (Fin 2)) ![i,j]).symm.trans (P.wire _)
  · simp only [supply,map_sum,logPoint_intervalWire_eq] at hstar
    rw [hn]
    have h := mul_le_mul_of_nonneg_left hstar hc.le
    simpa only [Function.comp_apply,hd,rawWireDistance,rawLogPrice,one_mul,mul_sum] using h

end TensorFrontier.Format
