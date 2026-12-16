import OAI.LinearAlgebra.SpectralBooks.Theorem
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
import OAI.LinearAlgebra.SpectralBooks.TriangleWidth
import OAI.LinearAlgebra.SpectralBooks.PlacedCoupledRelocation
import TensorFrontier.PriceSpace

/-!
# The shared-bit price on a Euclidean sector

The map into the complex plane need not be injective. The proof factors
the spectral chart through its image by distance zero. This includes
straight and collapsed sectors in the same argument.
-/
noncomputable section
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks SiteTensor Set Real
open scoped Classical
namespace TensorFrontier.Sector

variable {F : Type*} [Field F] {X : Type} [MetricSpace X]

abbrev Domain := sectorDomain (Icc 0 1)
abbrev bit (F : Type*) [Field F] := Raw.diagonal (Fin 3) F (Fin 2)

def tri (P : SpectralPlacementPrices F X) (x y z : X) := P.price (bit F) ![x,y,z]

theorem convex_bit (P : SpectralPlacementPrices F X) (h : CATZero X) :
    P.JointlyConvexDiagonal h := by
  intro I _ _ x y t ht
  apply P.price_le_of_common_fraction _ x _ y t ht
  · intro i; rw [dist_comm]; exact h.segment_left _ _ ht
  · intro i; exact h.segment_right _ _ ht

def plane (a R c : ℝ) : ℝ × ℝ →ₗ[ℝ] ℂ where
  toFun p := ⟨p.1*a+p.2*R*c,p.2*R*√(1-c^2)⟩
  map_add' := by intro p q; apply Complex.ext <;> simp <;> ring
  map_smul' := by intro t p; apply Complex.ext <;> simp <;> ring

theorem plane_sq (a R c : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) (p q : ℝ × ℝ) :
    dist (plane a R c p) (plane a R c q)^2 =
      (p.1-q.1)^2*a^2 + (p.2-q.2)^2*R^2 + (p.1-q.1)*(p.2-q.2)*(2*a*R*c) := by
  rw [dist_eq_norm,← map_sub,Complex.sq_norm,Complex.normSq_apply]
  change ((p.1-q.1)*a+(p.2-q.2)*R*c)*((p.1-q.1)*a+(p.2-q.2)*R*c) +
    (p.2-q.2)*R*√(1-c^2)*((p.2-q.2)*R*√(1-c^2)) = _
  rw [← sq,← sq,mul_pow,Real.sq_sqrt (by nlinarith)]
  ring

theorem on_patch (P : SpectralPlacementPrices F X) (h : CATZero X)
    (f : ℝ × ℝ → X) (L : ℝ × ℝ →ₗ[ℝ] ℂ)
    (hd : ∀ p ∈ Domain, ∀ q ∈ Domain, dist (f p) (f q) = dist (L p) (L q))
    {u v w : ℝ × ℝ} (hu : u ∈ Domain) (hv : v ∈ Domain) (hw : w ∈ Domain) :
    tri P (f u) (f v) (f w) =
    (dist (f u) (f v) + dist (f v) (f w) + dist (f w) (f u))/2 := by
  let C := L '' Domain
  have hc : Convex ℝ C := (convex_sectorDomain (convex_Icc 0 1)).linear_image L
  let e (x : ℂ) : X := if h : x ∈ C then f h.choose else f u
  have he (x : ℂ) (hx : x ∈ C) (y : ℂ) (hy : y ∈ C) : dist (e x) (e y) = dist x y := by
    simp only [e,dite_eq_left hx,dite_eq_left hy]
    rw [hd _ hx.choose_spec.1 _ hy.choose_spec.1,hx.choose_spec.2,hy.choose_spec.2]
  have el (x : ℝ × ℝ) (hx : x ∈ Domain) : e (L x) = f x := by
    have hi : L x ∈ C := mem_image_of_mem L hx
    unfold e
    rw [dite_eq_left hi,← dist_eq_zero,hd _ hi.choose_spec.1 _ hx,hi.choose_spec.2,dist_self]
  have sub : (({L u,L v,L w} : Finset ℂ) : Set ℂ) ⊆ C := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl
    · exact mem_image_of_mem L hu
    · exact mem_image_of_mem L hv
    · exact mem_image_of_mem L hw
  have law := P.flatDiagonalLaw_chart h (convex_bit P h) hc he
    {L u,L v,L w} (Finset.insert_nonempty _ _) sub
  rw [meanWidth_triangle] at law
  simp only [Finset.image_insert,Finset.image_singleton,el _ hu,el _ hv,el _ hw] at law
  have hall : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  unfold tri bit
  rw [P.price_binaryDiagonal_eq,hall,hd u hu v hv,hd v hv w hw,hd w hw u hu]
  simpa using law

end TensorFrontier.Sector
