import PrimeBounds.Spokes
import PrimeBounds.Switch
/-! # An antipodal ray with a controlled three-site price -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]

namespace Twist
open OAI.LinearAlgebra.SpectralBooks.Book

def allowance (s : ℝ) := 2 + 17*s^2 + s/1250

structure Wedge (P : SpectralPlacementPrices K X) where
  old : ℝ → ℝ → X
  ray : ℝ → X
  plane (x y z w : ℝ) : dist (old x y) (old z w)^2 = (x-z)^2 + (y-w)^2
  along {s t : ℝ} : s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → dist (ray s) (ray t) = |s-t|
  opposite (x y : ℝ) {s : ℝ} : s ∈ Icc (0:ℝ) 1 →
    dist (old x y) (ray s) = dist (old x y) (old 0 0) + s
  shared {s : ℝ} : 0 < s → s ≤ 1/50 →
    P.diagonal {ray s,old 1 0,old (-1) 0} ≤ allowance s

theorem three_cost {s : ℝ} (hs : 0 < s) (hb : s ≤ 1/50)
    (P : SpectralPlacementPrices K X) (hX : CATZero X)
    {f : Eu (Fin 64) → X} {x y z : X} (hx : Tip f x s) (hy : Tip f y 1) (hz : Tip f z 1) :
    P.diagonal {x,y,z} ≤ allowance s := by
  have ht : ∀ i, Tip f (![y,z,x] i) (![1,1,s] i) := by
    intro i
    fin_cases i
    · exact hy
    · exact hz
    · exact hx
  have he := spine_bound P hX (q:=64) finrank_euclideanSpace_fin (by norm_num)
    (r:=s/2) (by positivity) (by linarith) ![y,z,x] ![1,1,s] ht
  have hi : Finset.univ.image ![y,z,x] = {x,y,z} := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
    ext w
    simp
    tauto
  rw [hi,Fin.sum_univ_three] at he
  simp [show s/(s/2) = 2 by field_simp] at he
  apply he.trans
  rw [add_assoc (spineHinge ..)]
  simpa [allowance] using Radius.three_tips hb hs

private abbrev J := Fin 64 ⊕ Unit
private abbrev eu := Eu J
private def i : J := .inr ()
private def point (a b : ℝ) : Lift eu := WithLp.toLp 2 (a • axis i,b)

private theorem point_dist (x y z w : ℝ) :
    dist (point x y) (point z w) ^ 2 = (x-z)^2 + (y-w)^2 := by
  rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
  change ‖x • axis i - z • axis i‖^2 + ‖y-w‖^2 = _
  rw [← sub_smul,norm_smul,norm_axis,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]

private theorem point_spine (x y : ℝ) (w : eu) (hw : w i = 0) :
    dist (horizontal w) (point x y) ^ 2 = ‖w‖^2 + dist (point x y) (point 0 0)^2 := by
  rw [point_dist,dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
  change ‖w - x • axis i‖^2 + ‖(0:ℝ)-y‖^2 = _
  simp [norm_sub_sq_real,real_inner_smul_right,hw,norm_smul,Real.norm_eq_abs]
  ring

theorem wedge (fl : Flats K) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y), Nonempty (Wedge Q) := by
  obtain ⟨P⟩ := fl.space (Lift eu)
  have hi : Isometry (horizontal (E:=eu)) := by
    apply Isometry.of_dist_eq
    intro u v
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2,dist_eq_norm]
    change ‖u-v‖^2 + ‖(0:ℝ)-0‖^2 = _
    simp
  obtain ⟨Y,met,Q,hY,⟨d⟩⟩ := (chart_shift hi i).opening P (innerProductSpace_catZero _)
  refine ⟨Y,met,Q,⟨⟨fun a b => d.old.map (point a b),fun s => d.unitPage (s • axis i),
    ?_,?_,?_,?_⟩⟩⟩
  · intro a b c e
    rw [d.old.isometry.dist_eq,point_dist]
  · intro s t hs ht
    have aux (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
        0 ≤ (r • axis i) i ∧ ‖r • axis i‖ ≤ 1 := by
      simp [norm_smul,Real.norm_of_nonneg hr.1,hr.1,hr.2]
    rw [d.unitPage_dist (aux _ hs).1 (aux _ ht).1 (aux _ hs).2 (aux _ ht).2,
      dist_eq_norm,← sub_smul,norm_smul,norm_axis,mul_one,Real.norm_eq_abs]
  · intro a b s hs
    rw [d.old.isometry.dist_eq]
    exact d.ray hY _ dist_nonneg hs (point_spine a b)
  · intro s hs hb
    let f := left Unit (I:=Fin 64)
    have hf : Isometry f := left_iso
    have he : ∀ u, ⟪f u,axis i⟫ = 0 := fun u => (dot_axis _ _).trans rfl
    have hm := (unit_tip hf (left_zero ..) (norm_axis i) he).map
      (d.old.isometry.comp hi)
    have hn := (unit_tip hf (left_zero ..) (by simp : ‖-axis i‖ = 1)
      (fun u => by rw [inner_neg_right,he,neg_zero])).map (d.old.isometry.comp hi)
    have hp := d.tip hf (left_zero ..) (fun _ => rfl) (norm_axis i) he (by simp)
      (a:=s) ⟨hs.le,by linarith⟩
    apply three_cost hs hb Q hY hp
    · simpa [point,horizontal,Function.comp_assoc] using hm
    · simpa [point,horizontal,Function.comp_assoc] using hn

end Twist
end PrimeBounds
