import PrimeBounds.Sheet
import OAI.LinearAlgebra.SpectralBooks.SpinePageWidth
import OAI.LinearAlgebra.SpectralBooks.SpineRadial
import PrimeBounds.Hinge

/-! # Charging tips against a common spine ball of arbitrary radius -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open OAI.LinearAlgebra.SpectralBooks.Book


def vertical (t : ℝ) : Lift E := WithLp.toLp 2 (0, t)
def upper (E : Type) [NormedAddCommGroup E] : Set (Lift E) :=
  {x | 0 ≤ x.snd ∧ ‖x‖ ≤ 1}

theorem convex_upper : Convex ℝ (upper E) := by
  have hc : Convex ℝ {x : Lift E | 0 ≤ x.snd} :=
    convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
  rw [show upper E = {x : Lift E | 0 ≤ x.snd} ∩ Metric.closedBall 0 1 by
    ext x; simp [upper]]
  exact hc.inter (convex_closedBall (0 : Lift E) 1)

def Tip (spine : E → X) (x : X) (height : ℝ) : Prop :=
  height ∈ Icc (0:ℝ) 1 ∧ ∃ f : Lift E → X,
    (∀ u ∈ upper E, ∀ v ∈ upper E, dist (f u) (f v) = dist u v) ∧
    (∀ u : E, ‖u‖ ≤ 1 → f (horizontal u) = spine u) ∧ f (vertical height) = x

variable {s : E → X} {x : X} {a : ℝ}

omit [InnerProductSpace ℝ E] in
theorem Tip.map (h : Tip s x a) {f : X → Y} (hf : Isometry f) :
    Tip (f ∘ s) (f x) a := by
  obtain ⟨ha,g,hg,hs,hx⟩ := h
  exact ⟨ha,f ∘ g, fun u hu v hv => (hf.dist_eq _ _).trans (hg u hu v hv),
    fun u hu => congrArg f (hs u hu),congrArg f hx⟩

theorem hor_mem {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) {u : E} (hu : ‖u‖ ≤ 1) :
    ‖r • u‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg hr.1]
  exact (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)).trans (by simpa)

theorem hor_scale (u : E) (r : ℝ) : r • horizontal u = horizontal (r • u) := by
  apply WithLp.ofLp_injective
  simp [horizontal]

theorem vert_scale (a r : ℝ) : r • (vertical a : Lift E) = vertical (r*a) := by
  apply WithLp.ofLp_injective
  simp [vertical]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (P : SpectralPlacementPrices K X) (hX : CATZero X)

include hX

theorem scaled_upper (f : Lift E → X)
    (hf : ∀ u ∈ upper E, ∀ v ∈ upper E, dist (f u) (f v) = dist u v)
    (B : Finset (Lift E)) (hB : B.Nonempty) {r : ℝ} (hr : 0 < r)
    (hm : ∀ u ∈ B, r • u ∈ upper E) :
    P.diagonal (B.image (fun u => f (r • u))) / r = meanWidth B hB := by
  let _ : DecidableEq (Lift E) := fun _ _ => Classical.propDecidable _
  have h := P.flatDiagonalLaw_chart hX (joint P hX) convex_upper hf
    (B.image (fun u => r • u)) (hB.image _) (by
      intro u hu
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
      exact hm w hw)
  rw [Finset.image_image] at h
  rw [div_eq_iff hr.ne',mul_comm]
  exact h.trans (meanWidth_smul B hB hr.le)

theorem scaled_tip (h : Tip s x a) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (B : Finset E) (h0 : 0 ∈ B) (hm : ∀ u ∈ B, ‖u‖ ≤ 1) :
    P.diagonal (B.image (fun u => s (r • u))) / r =
      meanWidth (B.image horizontal) (Finset.Nonempty.image ⟨0,h0⟩ _) ∧
    P.diagonal (insert x (B.image (fun u => s (r • u)))) / r =
      meanWidth (insert (vertical (a/r)) (B.image horizontal)) (Finset.insert_nonempty _ _) := by
  obtain ⟨ha,f,hf,hs,hx⟩ := h
  have hb : ∀ u ∈ B.image horizontal, r • u ∈ upper E := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    rw [hor_scale]
    simpa [upper,horizontal] using hor_mem ⟨hr.le,hr'⟩ (hm v hv)
  have he : (B.image horizontal).image (fun u => f (r • u)) =
      B.image (fun u => s (r • u)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro u hu
    rw [Function.comp_apply,hor_scale,hs _ (hor_mem ⟨hr.le,hr'⟩ (hm u hu))]
  rw [← he]
  refine ⟨scaled_upper P hX f hf _ _ hr hb, ?_⟩
  have hv : r • (vertical (a/r) : Lift E) = vertical a := by
    rw [vert_scale,mul_div_cancel₀ a hr.ne']
  have hu : r • (vertical (a/r) : Lift E) ∈ upper E := by
    rw [hv]
    simpa [upper,vertical,Real.norm_of_nonneg ha.1] using ha
  have ht := scaled_upper P hX f hf (insert (vertical (a/r)) (B.image horizontal))
    (Finset.insert_nonempty _ _) hr (by
      intro v hv'
      rcases Finset.mem_insert.mp hv' with rfl | h
      · exact hu
      · exact hb v h)
  rw [Finset.image_insert,hv,hx] at ht
  exact ht

theorem spine_bound {I : Type} [Fintype I] [Nonempty I] {q : ℕ}
    (hd : Module.finrank ℝ E = q) (hq : 0 < q) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (t : I → X) (a : I → ℝ) (ht : ∀ i, Tip s (t i) (a i)) :
    P.diagonal (Finset.univ.image t) ≤
      r * Radius.c * (chiMean q + ∑ i, spineHinge q (a i / r)) := by
  let δ (S : Finset X) := P.diagonal S / r
  have hsub : IntersectingSubmodular δ := by
    intro A B h
    simp only [δ,← add_div]
    exact div_le_div_of_nonneg_right (P.intersectingSubmodular h) hr.le
  have h := diagonal_le_spineBall_of_meanWidth δ
    (fun _ _ e => div_le_div_of_nonneg_right (P.diagonal_mono e) hr.le) hsub
    (fun u => s (r • u)) t (fun i => a i / r)
    (fun B h0 hm => (scaled_tip P hX (ht (Classical.arbitrary I)) hr hr' B h0 hm).1)
    (fun i B h0 hm => (scaled_tip P hX (ht i) hr hr' B h0 hm).2)
  rw [spineBallExpectation_eq_radial hd hq] at h
  rw [mul_assoc r,mul_comm r]
  exact (div_le_iff₀ hr).mp h

end PrimeBounds
