/- The finite-coordinate argument adapts OpenAI, openai/math,
lean/OAI/Hierarchy/DegreeBorderProjection.lean, revision
231fff3d84657fd4e36282e32c099d048bbe6b68, licensed under Apache-2.0,
to simultaneous truncation and sums of general substitutions. -/
import TensorFrontier.Window
import TensorFrontier.Quadratic

/-! # From a simultaneous border bound to a degree-component border bound -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
open OAI.Computability.BorderVNP Build
namespace Model
variable {F K σ τ I : Type} [Field F] [Field K] [Fintype σ] [Fintype τ]
  {m : Model} {s t d D N : ℕ} {p : MvPolynomial σ F}
  (S : Finset I) (a : I → F) (Y : I → σ → MvPolynomial τ F)

def applySum (p : MvPolynomial σ F) :=
  ∑ u ∈ S, C (a u) * aeval (Y u) p

def simBound (r s : ℕ) := s*((r+1)^2*4 + (r+1)^2*4 + 1) + (r+1)^2*4

def transferCost (s D N r : ℕ) :=
  2 + 3 * (N * ((D+1) * (simBound r (singleCost s D)+1) + 2))

theorem simulate [Infinite F] (h : m.computes s p) (size : S.card ≤ N)
    (hy : ∀ u i, (Y u i).totalDegree ≤ 2) :
    m.computes (transferCost s D N (Fintype.card τ)) (applySum S a Y (clip D p)) := by
  let b := simCost τ (singleCost s D)
  have ht (u : I) : Build m ∅ ((D+1)*(b+1)+1) (C (a u)*aeval (Y u) (clip D p)) := by
    have hv := Build.sum (range (D+1))
      (fun i => aeval (Y u) (homogeneousComponent i p))
      (fun i hi => (h.component (D := D) (Nat.le_of_lt_succ
        (mem_range.mp hi))).substitute _ (hy u))
    rw [card_range] at hv
    rw [mul_comm (C (a u)),clip,map_sum]
    exact hv.scale (a u)
  exact (realize (Build.sum S _ fun i _ => ht i)).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size)) _)

omit [Fintype τ] in
theorem distribute (p : MvPolynomial σ F) :
    applySum S a Y (clip D p) =
    ∑ j : Window σ D, C (vector D p j) * applySum S a Y (monomial j.1 1) := by
  rw [expansion]
  simp only [applySum,map_sum,map_mul,aeval_C,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun u _ => mul_left_comm _ _ _

def equation (D d : ℕ) (i : DegreeMonomial τ d) : MvPolynomial (Window σ D) F :=
  ∑ j, X j * C ((applySum S a Y (monomial j.1 1)).coeff i.1)

omit [Fintype τ] in
theorem transform (D d : ℕ) (p : MvPolynomial σ F) :
    (fun i => eval (vector D p) (equation S a Y D d i)) =
    coeffVector d (applySum S a Y (clip D p)) := by
  funext i
  rw [distribute]
  simp only [equation,map_sum,map_mul,eval_X,eval_C,coeffVector,coeff_sum,coeff_C_mul]

omit [Fintype σ] [Fintype τ] in
theorem extend_sum (f : F →+* K) (p : MvPolynomial σ F) :
    MvPolynomial.map f (applySum S a Y p) =
    applySum S (f ∘ a) (fun u => MvPolynomial.map f ∘ Y u) (MvPolynomial.map f p) := by
  simp only [applySum,map_sum,map_mul,map_C,Function.comp_apply]
  exact sum_congr rfl fun i _ => congrArg (fun z => C (f (a i)) * z) (map_eval₂ f (Y i) p)

/-- Linear dependence on the input coefficient vector suffices, even
though the substitutions can be nonlinear in the destination variables. -/
theorem through.transfer (h : m.through D s p) (hp : p.totalDegree ≤ D)
    {g : MvPolynomial τ F} (red : Quadratic N p g) (d : ℕ) :
    m.border d (transferCost s D N (Fintype.card τ)) g := by
  obtain ⟨S,a,Y,size,hy,rfl⟩ := red
  let f := algebraMap F (AlgebraicClosure F)
  let b := f ∘ a
  let Z := fun u => MvPolynomial.map f ∘ Y u
  have hz (u i) : (Z u i).totalDegree ≤ 2 := (degree_map f _).trans_le (hy u i)
  have e : clip D (MvPolynomial.map f p) = MvPolynomial.map f p :=
    clip_eq ((degree_map f _).trans_le hp)
  change coeffVector d (MvPolynomial.map f (applySum S a Y p)) ∈ _
  rw [extend_sum,← e,← transform]
  apply imageClosure_mono _ (imageClosure_polynomial h (equation S b Z D d))
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  exact ⟨_,simulate S b Z hq size hz,(transform S b Z D d q).symm⟩

end Model
end TensorFrontier
