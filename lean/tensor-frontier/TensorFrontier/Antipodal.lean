import TensorFrontier.TriplePrice
import TensorFrontier.FullSupport

/-!
# A three-way lower bound on a general arrangement of antipodal wires

The loss depends on the placement and the number of allowed partitions.
It does not depend on the nonzero coefficients of the tensor.
-/
noncomputable section
open OAI OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators RealInnerProductSpace
namespace TensorFrontier.Robust

variable {K I H σ : Type} [Field K] [Fintype I]
  {s d t : ℕ} {w L : ℝ}

variable {E : Type} [Fintype E] [Nonempty E]
open State

theorem antipodal (P : HomogeneousFlat K d) (copy : CopyLaw P.prices)
    (x : E × Bool ↪ Space d) (unit : ∀ i, ‖x i‖ = 1)
    (opp : ∀ e, x (e,true) = -x (e,false))
    (ht : 0 < t) (T : Values K (E × Bool) t) (h : FullOn univ T) :
    P.prices.price (ForceSelection.raw T) x =
      ∑ _ : E × Bool, Real.logb 2 (Fintype.card (Fin t)) := by
  apply (congrArg (fun R : Raw.{0} (E × Bool) K => P.prices.price R x)
    (IncidenceGraph.raw_with_finiteLeg (array T) (fun _ => Fin.fintype t))).trans
  simp only [Fintype.card_fin]
  apply le_antisymm
  · have up := P.prices.transport (array T) x (fun _ => 0)
    rw [P.prices.collapsed,dist_zero_right,Real.norm_eq_abs] at up
    refine (le_abs_self _).trans (up.trans (sum_le_sum ?_))
    intro i _
    rw [dist_zero_right,unit,one_mul,
      show Fintype.card ((array T).Leg i) = t from Fintype.card_fin t]
  · have diam (e : E) : dist (x (e,false)) (x (e,true)) = 2 := by
      rw [opp,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ (x (e,false)),norm_smul,unit]
      norm_num
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,← two_mul]
    exact all_wires_lower P.prices copy x diam ht _ T h

omit [Nonempty E] in
theorem opposite_zero {x : E × Bool → Space d} (opp : ∀ e, x (e,true) = -x (e,false)) :
    ∑ i, x i = 0 := by
  simp [Fintype.sum_prod_type,opp]

variable [Fintype H] [DecidableEq H] {o : I → H} {v : H → ℝ}

def Demands (x : I → Space d) (o : I → H) (v : H → ℝ) (L : ℝ) :=
  ∀ (j : Split v) (i : Fin 3),
    L^2 * weight v (j.cells i) * (1-weight v (j.cells i)) ≤
      ‖gather (j.color ∘ o) x i‖^2

def loss (P : HomogeneousFlat K d) (x : I → Space d) (v : H → ℝ) :=
  2 * Real.sqrt (2 * (Fintype.card I:ℝ) *
    (1 + P.prices.price (Raw.diagonal I K (Fin 2)) x * Real.logb 2 (Fintype.card (Split v))))

variable [Nonempty I] [DecidableEq I]

theorem total_price (P : HomogeneousFlat K d) (x : I → Space d)
    (unit : ∀ i, ‖x i‖ = 1) (zero : ∑ i, x i = 0)
    (total : weight v univ = 1) (demand : Demands x o v L) (pos : 0 < L)
    (ht : 2 ≤ t) {T : Values K I t} (hn : T ≠ 0)
    (cost : P.prices.price (ForceSelection.raw T) x =
      ∑ _ : I, Real.logb 2 (Fintype.card (Fin t)))
    (cl : T ∈ affineZariskiClosure ((fun Y => ∑ j, Y j) '' terms v o s)) :
    L/2 * Real.logb 2 t ≤ Real.logb 2 s + loss P x v * Real.sqrt (Real.logb 2 t) := by
  let z := Real.logb 2 t
  have hz : 0 < z := Real.logb_pos (by norm_num) (by exact_mod_cast ht)
  obtain ⟨Y,hY,j,_,g,_,support,err,_⟩ :=
    @HomogeneousFlat.one_summand_forces K _ I _ _ _ (fun _ => Fin t)
      (fun _ => Fin.fintype t) (Split v) _ _ P x unit (terms v o s) T cl hn cost 1 (by norm_num)
  have hsum : ∑ i, z • x i = 0 := by rw [← Finset.smul_sum,zero,smul_zero]
  simp only [Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul] at err
  let X := fun i => z • x i
  have control := grouped_test P (j.color ∘ o) X g (hY j) support err
  have unit_mass : ∑ i, weight v (j.cells i) = 1 :=
    (sum_fiberwise univ j.color v).trans total
  have loads (i : Fin 3) : (L*z)^2 * weight v (j.cells i) * (1 - weight v (j.cells i)) ≤
      ‖gather (j.color ∘ o) X i‖^2 := by
    have e : gather (j.color ∘ o) X i = z • gather (j.color ∘ o) x i :=
      (Finset.smul_sum ..).symm
    rw [e,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
    convert mul_le_mul_of_nonneg_left (demand j i) (sq_nonneg z) using 1
    ring
  have w := three_load _ control ((gather_sum _ _).trans hsum)
    (fun i => weight v (j.cells i)) (fun i => (j.weights total i).2) unit_mass
    (mul_pos pos hz) loads
  unfold loss
  rw [mul_assoc 2 (Real.sqrt _),← Real.sqrt_mul' _ hz.le]
  rw [show ∀ a : ℝ, 2 * ((Fintype.card I:ℝ)*Real.logb 2 t)*a = 2 * Fintype.card I * a * z
    from fun a => by ring] at w
  unfold z at *
  linarith


end TensorFrontier.Robust
