import PrimeBounds.CubePrice

/-! # Opening one cube in an ambient spectral space -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "C₁" => coordinateCube ι 1
local notation "C₂" => coordinateCube ι 2
local notation "D₁" => coordinateCubeCorners ι 1
local notation "D₂" => coordinateCubeCorners ι 2


structure Opened (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y)
    (b : E → X) where
  old : PriceEmbedding P Q
  page : E → Y
  iso : Chart page
  agree : Set.EqOn (old.map ∘ b) page C₁
  fixed : ∀ z : X, ∃ k : ℝ, ∀ T : Finset E, D₁ ⊆ T → (T : Set E) ⊆ C₂ →
    Q.diagonal (insert (old.map z) (T.image page)) = Q.diagonal (T.image page) + k

omit [Fintype ι] in
theorem twice_in {v : E} (hv : v ∈ C₁) : (2:ℝ) • v ∈ C₂ := by
  intro i
  have e : -1 ≤ v i ∧ v i ≤ 1 := hv i
  change -2 ≤ ((2:ℝ) • v) i ∧ ((2:ℝ) • v) i ≤ 2
  simp only [PiLp.smul_apply, smul_eq_mul]
  constructor <;> linarith

variable {b : EuclideanSpace ℝ ι → X}

theorem Chart.opening [Nonempty ι] (hb : Chart b) (P : SpectralPlacementPrices K X)
    (hX : CATZero X) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y), CATZero Y ∧
      Nonempty (Opened P Q b) := by
  let V := b '' C₂
  let B := (D₂).image b
  have hv : b 0 ∈ V := mem_image_of_mem b center_two
  have hbne : B.Nonempty := (coordinateCubeCorners_nonempty ι 2).image _
  have hB : (B : Set X) ⊆ V := by
    unfold B
    rw [Finset.coe_image]
    exact Set.image_mono corners_two
  have hp : 0 < P.diagonal B := by
    unfold B
    rw [hb.outer P hX]
    exact mul_pos (by norm_num) innerCubeWidth_pos
  obtain ⟨Y,m,Q,hY,⟨d⟩⟩ := relative_double P hv hbne hB hp (by
    intro T hbt ht
    have eq := hb.absorb P hX T ht
    change P.diagonal (B ∪ T) = _ at eq
    rw [Finset.union_eq_right.mpr hbt] at eq
    exact eq.symm)
  let c := d.fresh ∘ b
  have hc : Chart c := by
    intro u hu v hv'
    exact (d.iso _ (mem_image_of_mem b hu) _ (mem_image_of_mem b hv')).trans (hb _ hu _ hv')
  have he : Set.EqOn (d.old.map ∘ b) c C₁ := by
    intro x hx
    have hy := twice_in hx
    have hx' := one_two hx
    apply d.middle _ (mem_image_of_mem b hx') _ (mem_image_of_mem b hy)
    · rw [hb _ center_two _ hx',hb _ center_two _ hy,dist_zero_left,dist_zero_left,norm_smul]
      norm_num
    · rw [hb _ hx' _ hy,hb _ center_two _ hy,dist_zero_left,dist_eq_norm,
        two_smul,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,← two_smul ℝ x,norm_smul]
      norm_num
  refine ⟨Y,m,Q,hY,⟨⟨d.old,c,hc,he,?_⟩⟩⟩
  intro z
  let I := (D₁).image c
  let D := (D₂).image c
  have hi : I.Nonempty := (coordinateCubeCorners_nonempty ι 1).image _
  refine ⟨Q.diagonal (insert (d.old.map z) I) - Q.diagonal I,?_⟩
  intro T hCT hT
  apply independent Q I D _ _ hi (Finset.image_subset_image hCT)
  · apply hc.absorb Q hY
    rw [Finset.coe_image]
    exact Set.image_mono hT
  · have ha := d.margin (insert z ((D₁).image b)) (Finset.insert_nonempty ..)
    have hleft : ((D₁).image b).image d.old.map = I := by
      rw [Finset.image_image]
      exact Finset.image_congr (fun _ hx => he (corners_one hx))
    have hright : B.image d.fresh = D := by
      unfold B D c
      rw [Finset.image_image]
    rw [← PriceMap_diag d.old (insert _ _),Finset.image_insert,hleft,hright] at ha
    unfold B at ha
    rw [hb.outer P hX] at ha
    have hd : Q.diagonal D = 2 * innerCubeWidth ι := hc.outer Q hY
    have hii : Q.diagonal I = innerCubeWidth ι := hc.inner Q hY
    linarith only [ha,hd,hii]

end PrimeBounds
