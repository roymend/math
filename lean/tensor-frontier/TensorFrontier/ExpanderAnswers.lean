import TensorFrontier.ExpanderGraph

/-!
# The two proposed expander bounds for the CAT(0) relaxation

Tomar, *Euclidean prices for tensors and graphs*, §10.2, paragraph
"Expanders and class two". Both bounds fail on the same sequence.
No assertion about actual tensor rank follows from these gaps.
-/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace TensorFrontier.Expanders

variable {V : Type} [Fintype V] {G : SimpleGraph V}

open Curve

theorem ratio_gap : (8:ℝ)/15 + 1/500 < 2/(2+√3) := by
  have h : √3 < 1733/1000 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem bounds {j : ℕ} (hj : 4 ≤ j) :
    0 < edges (exampleGraph j) ∧
    sdp (exampleGraph j) ≤ 8/15 * edges (exampleGraph j) ∧
    (8/15 + 1/500) * edges (exampleGraph j) < kappa (exampleGraph j) := by
  obtain ⟨_,ht,hr,he,_⟩ := family j hj
  obtain ⟨_,p,q,f,_⟩ := constants hj
  have e : 0 < edges (exampleGraph j) := by
    rw [hr.edges_eq]
    positivity
  refine ⟨e,?_,(mul_lt_mul_of_pos_right ratio_gap e).trans_le (cone_lower ht)⟩
  have g : sigma j/(2 * deg j) < 1/30 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact (he.sdp_bound hr p q.le).trans
    (mul_le_mul_of_nonneg_right (by linarith) e.le)

/-- A margin proportional to the number of edges, already for the
field of order 512. -/
theorem gap {j : ℕ} (hj : 4 ≤ j) :
    sdp (exampleGraph j) + edges (exampleGraph j)/500 < kappa (exampleGraph j) := by
  obtain ⟨_,a,b⟩ := bounds hj
  linarith only [a,b]

/-- A concrete counterexample to the universal SDP bound. -/
theorem counterexample :
    (exampleGraph 4).Connected ∧ triangleFree (exampleGraph 4) ∧
    regular (exampleGraph 4) 511 ∧ expansion (exampleGraph 4) 33 ∧
    Fintype.card (vertex 4) = 262144 ∧
    sdp (exampleGraph 4) < kappa (exampleGraph 4) := by
  obtain ⟨h,t,r,e,n⟩ := family 4 le_rfl
  norm_num [deg,size,sigma] at r e n
  refine ⟨h,t,r,e,?_,?_⟩
  · rw [Fintype.card_prod]
    exact_mod_cast n
  · linarith only [gap (j := 4) le_rfl,(bounds (j := 4) le_rfl).1]

/-- For arbitrary lower bounds on the degree and upper bounds on
relative spectral error, the same example beats both proposed
inequalities. C is the arbitrary implicit constant in the second. -/
theorem no_constant (C R ε : ℝ) (hp : 0 < ε) :
    ∃ j : ℕ, 4 ≤ j ∧ R < deg j ∧ 0 < deg j ∧ 0 < sigma j ∧
    sigma j/deg j < ε ∧
    (exampleGraph j).Connected ∧ triangleFree (exampleGraph j) ∧
    regular (exampleGraph j) (deg j) ∧ expansion (exampleGraph j) (sigma j) ∧
    (∀ w : ℝ, w ≠ deg j → ∀ f : vertex j → ℝ, (∃ i, f i ≠ 0) →
      (∀ i, applyA (exampleGraph j) f i = w * f i) → |w| ≤ sigma j) ∧
    sdp (exampleGraph j) + edges (exampleGraph j)/500 < kappa (exampleGraph j) ∧
    (1/2 + C*(sigma j/deg j)) * edges (exampleGraph j) < kappa (exampleGraph j) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max R (max (3/ε) (90*|C|)))
    (by norm_num : (1:ℝ) < 2)
  let j := n+4
  have hj : 4 ≤ j := by unfold j; omega
  have lt : max R (max (3/ε) (90*|C|)) < (2:ℝ)^j :=
    hn.trans_le (pow_le_pow_right₀ (by norm_num) (by unfold j;omega))
  obtain ⟨hR,hε,hC⟩ := (show R < (2:ℝ)^j ∧ 3/ε < (2:ℝ)^j ∧ 90*|C| < (2:ℝ)^j by
    simpa only [max_lt_iff] using lt)
  obtain ⟨_,p,q,_,k⟩ := constants hj
  obtain ⟨h,t,r,e,_⟩ := family j hj
  have ph : 0 < (2:ℝ)^j := by positivity
  refine ⟨j,hj,?_,p,q,k.trans_lt ?_,h,t,r,e,fun _ hw f hn hv =>
    e.eigen r f hn hv hw,gap hj,?_⟩
  · unfold deg size
    nlinarith [pow_ge_sixteen j hj]
  · rw [div_lt_iff₀ ph]
    linarith only [(div_lt_iff₀ hp).mp hε]
  · have c : C * (sigma j/deg j) ≤ |C| * (3/(2:ℝ)^j) :=
      mul_le_mul (le_abs_self C) k (by positivity) (abs_nonneg _)
    have d : |C| * (3/(2:ℝ)^j) < 1/30 := by
      rw [← mul_div_assoc,div_lt_iff₀ ph]
      linarith only [hC]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [c,d])
      (edges_nn _)) (bounds hj).2.2

end TensorFrontier.Expanders
