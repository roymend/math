import PrimeBounds.Core

/-!
# Formulations used in the papers

This file collects the sheet construction in a single statement, identifies the
free scalar field by its coordinate derivatives, and spells out the meaning of
superquadratic cost. It has no dependency on the large flat existence proof.
-/

noncomputable section
namespace PrimeBounds
open OAI.LinearAlgebra.SpectralBooks OAI.HyperbolicObstruction
open Filter Circuit Circuit.Solve

section Sheet
variable {K X ι : Type} [Field K] [MetricSpace X] [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A new half-ball, preserving the original prices. The distance identity
extends to the entire cylinder with base and height of radius one. -/
theorem relative_sheet (P : SpectralPlacementPrices K X) (hX : CATZero X)
    (f : E → X) (hf : Isometry f) (i : ι) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y)
        (e : PriceEmbedding P Q) (b : E → Y), CATZero Y ∧
      (∀ u v : E, 0 ≤ u i → 0 ≤ v i → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        dist (b u) (b v) = dist u v) ∧
      (∀ v : E, v i = 0 → ‖v‖ ≤ 1 → b v = e.map (f v)) ∧
      ∀ (x : X) (p q : E) (r s : ℝ), p i = 0 → ‖p‖ < 1 →
        q i = 0 → ‖q‖ ≤ 1 → 0 ≤ r → s ∈ Set.Icc (0:ℝ) 1 →
        (∀ w : E, w i = 0 → dist (f w) x ^ 2 = dist w p ^ 2 + r^2) →
        dist (e.map x) (b (q + s • axis i)) ^ 2 = dist p q ^ 2 + (r+s)^2 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨Y,met,Q,hY,⟨d⟩⟩ := (chart_shift hf i).opening P hX
  exact ⟨Y,met,Q,d.old,d.unitPage,hY,fun _ _ => d.unitPage_dist,
    fun _ => d.unitPage_agree,fun x _ _ _ _ => d.normal hY x⟩

open OAI.LinearAlgebra.SpectralBooks.Book
open scoped RealInnerProductSpace

/-- The normal comparison in Lemma 4.1, including the sign of the gradient. -/
theorem Opened.slope {Y : Type} [MetricSpace Y]
    {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y} {b : E → X}
    (d : Opened P Q b) (hY : CATZero Y) (i : ι) (x : X) {v : E}
    (hv : v ∈ interior (coordinateCube ι 2)) (ht : 1 < v i)
    (hp : 0 < dist (d.page v) (d.old.map x))
    (hd : DifferentiableAt ℝ (fun w => dist (d.page w) (d.old.map x)) v) :
    let g := gradient (fun w => dist (d.page w) (d.old.map x)) v
    ‖g‖ = 1 ∧ 0 ≤ ⟪axis i, g⟫ := by
  let v₀ : LiftSphere E := ⟨horizontal (axis i), mem_sphere_zero_iff_norm.mpr
    (by simp [horizontal])⟩
  have lip := patch_lipschitzOn_dist d.iso (d.old.map x)
  have hg : ‖gradient (fun w => dist (d.page w) (d.old.map x)) v‖ ≤ 1 := by
    simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hv) lip
  refine unit_gradient_of_outward_integral (widthSphereMeasure v₀)
    (isCompact_coordinateCube 1) (norm_axis i) hp hg ?_ (d.outward hY i v₀ x v hv ht hp hd)
  intro w hw
  rw [axis_dot, PiLp.sub_apply]
  exact sub_neg.mpr (lt_of_le_of_lt (hw i).2 ht)

end Sheet

section Plane
open OAI.LinearAlgebra.SpectralBooks.Book
open scoped Classical RealInnerProductSpace
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

local notation "V" => Eu (ι ⊕ Unit)
local notation "j₀" => (Sum.inr () : ι ⊕ Unit)

/-- Coordinates (x,y) in the plane normal to the common spine. -/
def planePoint (ι : Type) [Fintype ι] [DecidableEq ι] (x y : ℝ) :
    Lift (Eu (ι ⊕ Unit)) :=
  WithLp.toLp 2 (x • axis (Sum.inr ()),y)

/-- Corollary 4.2. The old Euclidean space is the orthogonal sum of the
spine, the last coordinate of V and the extra real coordinate of Lift V.
The new ray runs along the last coordinate of the half-ball. -/
theorem opposite_plane (P : SpectralPlacementPrices K (Lift V)) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y)
        (e : PriceEmbedding P Q) (b : V → Y), CATZero Y ∧
      (∀ u v : V, 0 ≤ u j₀ → 0 ≤ v j₀ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        dist (b u) (b v) = dist u v) ∧
      (∀ v : V, v j₀ = 0 → ‖v‖ ≤ 1 → b v = e.map (horizontal v)) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, dist (b (s • axis j₀)) (b (t • axis j₀)) = |s-t|) ∧
      ∀ x y : ℝ, ∀ s ∈ Set.Icc (0:ℝ) 1,
        dist (e.map (planePoint ι x y)) (b (s • axis j₀)) = Real.sqrt (x^2+y^2) + s := by
  have hi : Isometry (horizontal (E:=V)) := by
    apply Isometry.of_dist_eq
    intro u v
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2,dist_eq_norm]
    change ‖u-v‖^2 + ‖(0:ℝ)-0‖^2 = _
    simp
  obtain ⟨Y,met,Q,hY,⟨d⟩⟩ := (chart_shift hi j₀).opening P (innerProductSpace_catZero _)
  refine ⟨Y,met,Q,d.old,d.unitPage,hY,fun _ _ => d.unitPage_dist,
    fun _ => d.unitPage_agree,?_,?_⟩
  · intro s hs t ht
    have aux (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
        0 ≤ (r • axis j₀) j₀ ∧ ‖r • axis j₀‖ ≤ 1 := by
      simp [norm_smul,Real.norm_of_nonneg hr.1,hr.1,hr.2]
    rw [d.unitPage_dist (aux _ hs).1 (aux _ ht).1 (aux _ hs).2 (aux _ ht).2,
      dist_eq_norm,← sub_smul,norm_smul,norm_axis,mul_one,Real.norm_eq_abs]
  · intro x y s hs
    apply d.ray hY _ (Real.sqrt_nonneg _) hs
    intro w hw
    rw [Real.sq_sqrt (by positivity),dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
    change ‖w - x • axis j₀‖^2 + ‖(0:ℝ)-y‖^2 = _
    simp [norm_sub_sq_real,real_inner_smul_right,hw,norm_smul,Real.norm_eq_abs]
    ring

end Plane

open scoped Classical in
/-- The diagonal of any nonempty family of unit tips over a fixed spine,
with the dimension and error term of Corollary 5.2. -/
theorem unit_tip_price {K X I : Type} [Field K] [MetricSpace X]
    [Fintype I] [Nonempty I] (P : SpectralPlacementPrices K X) (hX : CATZero X)
    {m : ℕ} (hm : 0 < m) {s : Eu (Fin (2*m)) → X}
    (t : I → X) (ht : ∀ i, Tip s (t i) 1) :
    P.diagonal (Finset.univ.image t) ≤
      3 * Real.sqrt (2*m) + Fintype.card I * ((2:ℝ)^m)⁻¹ := by
  have h := spine_bound P hX (q:=2*m) finrank_euclideanSpace_fin (by omega)
    (r:=1) zero_lt_one le_rfl t (fun _ => 1) ht
  simp only [one_mul,div_one] at h
  exact h.trans (Radius.unit_tips hm)

/-- Word price inequality in terms of the number of labels, before
supplying the spectral flat from the hierarchy. -/
theorem word_cost_of_flats {K L H : Type} [Field K] [Fintype L] [Nonempty L] [Fintype H]
    (fl : Flats K) {k h : ℕ} (hk : 0 < k) (hh : 0 < h)
    (hw : 2 * Path.width k ≤ (2:ℝ)^h) {R : ℝ} (hr : 2 * fee L ≤ R)
    (hc : (Fintype.card H : ℝ) ≤ (2:ℝ)^R)
    (he : Expansion (H:=H) (Path.menu k) (word (Path.order k) K (L:=L))) :
    fee L / (10^10 * Path.width k) ≤
      3*(R-2*fee L) + 4*h*(3*Real.sqrt (2*h)+1) := by
  have : Nonempty H := Path.labels_exist he
  have hp : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hl : fee H ≤ R := by
    by_contra! e
    have ht := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) e
    rw [fee,Real.rpow_logb (by norm_num) (by norm_num) hp] at ht
    exact (not_lt_of_ge hc) ht
  have est := Path.alternating_bound fl hk hh hw hl hr he
  rw [Path.gain,div_mul_eq_mul_div,one_mul] at est
  exact est.trans_eq (by ring)

namespace Circuit
open scoped Classical
variable {K I : Type} [Field K]

private theorem vanishing [Fintype I] [DecidableEq I] (d : (I → K) →ₗ[K] K)
    (h : ∀ i, d (Pi.single i 1) = 0) (v : I → K) : d v = 0 := by
  have he : v = ∑ i, v i • (Pi.single i (1 : K) : I → K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,h,smul_zero]

/-- The zero first variation condition is precisely vanishing of every partial. -/
theorem still_iff_partials [Fintype I] (a : RF K I) :
    a ∈ still K I ↔ ∀ i, partialD i a = 0 := by
  constructor
  · intro h i
    exact partial_still h i
  · intro h v
    exact vanishing (variation a) h v

/-- All permitted solve scalars form a subfield of the rational function field. -/
def constantField (K I : Type) [Field K] : Subfield (RF K I) where
  carrier := still K I
  zero_mem' := zero_still
  one_mem' := one_still
  add_mem' := by
    intro x y hx hy v
    rw [part_add,hx,hy,add_zero]
  mul_mem' := by
    intro x y hx hy v
    rw [part1,hx,hy,mul_zero,zero_mul,add_zero]
  neg_mem' := by
    intro x hx v
    rw [← neg_one_mul x,part1,hx,minus_still (K:=K) (I:=I) v,mul_zero,zero_mul,add_zero]
  inv_mem' := by
    intro x hx
    by_cases e : x = 0
    · rw [e,inv_zero]
      exact zero_still
    intro v
    have h : part 1 (x⁻¹*x) v = 0 := by rw [inv_mul_cancel₀ e]; exact one_still v
    rw [part1,hx,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right e

end Circuit

open Path.Sizes

/-- Even after division by n², the lower bound grows past every constant. -/
theorem rate_superquadratic (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 10^18 * (C * (n : ℝ)^2) < solveRate n := by
  have hl := Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)
  have hx : Tendsto (fun n : ℕ => lg n) atTop atTop := hl.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => lg (lg n)) atTop atTop := hl.comp hx
  filter_upwards [eventually_large,hy.eventually (eventually_gt_atTop (216 * 10^18 * |C|))]
    with n hn hc
  let y := lg (lg n)
  have hpos : 0 < y := lt_of_lt_of_le zero_lt_one hn.second
  have hp : 0 < power y := hpos.trans_le (power_bounds hn.second).1
  have hg : 10^18 * C * power y < lg n := by
    have hc' : 216 * 10^18 * |C| < y := hc
    have a : 10^18 * C * power y ≤ 10^18 * |C| * y^2 :=
      mul_le_mul (by gcongr; exact le_abs_self _) (power_bounds hn.second).2 hp.le (by positivity)
    have b := mul_lt_mul_of_pos_right hc' (sq_pos_of_pos hpos)
    have c : y^3 ≤ 216*lg n := cube (lg n) (by linarith [hn.scale]) hpos.le
    linarith
  change _ < (n:ℝ)^2 * lg n / power y
  apply (lt_div_iff₀ hp).mpr
  linarith [mul_lt_mul_of_pos_left hg (sq_pos_of_pos hn.positive)]

/-- A full solver may output any vector satisfying the equations. -/
def DenseSolve (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (T : Set (FieldOf K (Fin n))),
    Run (still K (Data (Fin n))) (start K (Data (Fin n))) s T →
    ∀ x : Fin n → FieldOf K (Fin n), Solves x → (∀ i, x i ∈ T) → solveRate n ≤ 10^18 * s

theorem dense_of_single (h : ∀ᶠ n : ℕ in atTop, SingleCoordinate n) :
    ∀ᶠ n : ℕ in atTop, DenseSolve n := by
  filter_upwards [h, eventually_ge_atTop 1] with n hn hp K _ s T r x hx he
  rw [unique_solution hx] at he
  let i : Fin n := ⟨0, by omega⟩
  exact hn K s T r i (he i)

/-- Output in any prescribed coordinate already exceeds every quadratic
budget, uniformly over all fields. -/
def BeyondQuadratic (C : ℝ) (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (T : Set (FieldOf K (Fin n))),
    Run (still K (Data (Fin n))) (start K (Data (Fin n))) s T →
    ∀ i, solution K (Fin n) i ∈ T → C * (n:ℝ)^2 < s

theorem beyond_quadratic_of_single (h : ∀ᶠ n : ℕ in atTop, SingleCoordinate n) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, BeyondQuadratic C n := by
  filter_upwards [h,rate_superquadratic C] with n hn hc K _ s T r i hi
  linarith [hn K s T r i hi]

namespace Circuit.Squared
variable {K M : Type} [Field K] [Fintype M]

/-- Entry i,k when the right factor is squared. -/
def rightProduct (K : Type) [Field K] (i k : M) : RF K (Inputs M) :=
  ∑ j : M, input K ((0,i,j) : Inputs M) * input K (1,j,k)^2

def transposeInputs (M : Type) : Inputs M ↪ Inputs M where
  toFun a := (a.1.rev,a.2.2,a.2.1)
  inj' := by
    rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Fin.rev_injective h.1,h.2.2,h.2.1⟩

theorem transpose_run {s : ℕ} {T : Set (RF K (Inputs M))}
    (h : Run (constants K (Inputs M)) (initial (constants K (Inputs M))) s T)
    (he : ∀ i k, rightProduct K i k ∈ T) :
    ∃ U, Run (constants K (Inputs M)) (initial (constants K (Inputs M))) s U ∧
      ∀ i k, product K i k ∈ U := by
  obtain ⟨U,r,hu⟩ := h.extendVars (transposeInputs M)
  refine ⟨U,r,fun i k => ?_⟩
  have eq : extendVars K (transposeInputs M) (rightProduct K k i) = product K i k := by
    simp only [rightProduct,product,map_sum,map_mul,map_pow,extendVars_input]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    rfl
  rw [← eq]
  exact hu _ (he _ _)

end Circuit.Squared
open Circuit.Squared

def RightTwistedProduct (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (s : ℕ) (T : Set (RF K (Inputs (Fin n)))),
    Run (constants K (Inputs (Fin n))) (initial (constants K (Inputs (Fin n)))) s T →
    (∀ i k, rightProduct K i k ∈ T) → (n:ℝ)^(2+1/90000:ℝ) ≤ 3221225472 * s

theorem TwistedProduct.right {n : ℕ} (h : TwistedProduct n) : RightTwistedProduct n := by
  intro K _ _ s T r e
  obtain ⟨U,r',e'⟩ := transpose_run r e
  exact h K s U r' e'

end PrimeBounds
