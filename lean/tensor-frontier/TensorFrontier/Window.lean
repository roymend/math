/- The finite-coordinate argument adapts OpenAI, openai/math,
lean/OAI/Hierarchy/DegreeBorderProjection.lean, revision
231fff3d84657fd4e36282e32c099d048bbe6b68, licensed under Apache-2.0,
to simultaneous truncation and sums of general substitutions. -/
import TensorFrontier.Simulate

/-!
# Closure through a degree bound

The approximants have unrestricted degree. All coefficients through
the designated degree are approximated simultaneously, over the
algebraic closure and with respect to polynomial equations.
-/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
open OAI.Computability.BorderVNP
namespace Model
variable {F K σ τ : Type} [Field F] [Field K] [Fintype σ] [Fintype τ]
  {m : Model} {s t d D : ℕ} {p : MvPolynomial σ F}

def Window (σ : Type) (D : ℕ) := {v : σ →₀ ℕ // v.degree ≤ D}

instance (σ : Type) [Fintype σ] (D : ℕ) : Fintype (Window σ D) :=
  (Finsupp.finite_of_degree_le D).fintype

def vector (D : ℕ) (f : MvPolynomial σ K) : Window σ D → K := fun j => f.coeff j.1

def through (m : Model) (D s : ℕ) (p : MvPolynomial σ F) : Prop :=
  vector D (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p) ∈
    imageClosure (vector D '' {g | m.computes s g})

theorem computes.through (h : m.computes s p) (D : ℕ) : m.through D s p :=
  subset_imageClosure _ ⟨_,h.map (algebraMap F (AlgebraicClosure F)),rfl⟩

theorem through.mono (h : m.through D s p) (le : s ≤ t) : m.through D t p :=
  imageClosure_mono (Set.image_mono fun _ h' => computes.mono h' le) h

def clip (D : ℕ) (f : MvPolynomial σ K) := ∑ i ∈ range (D+1), homogeneousComponent i f

omit [Fintype σ] in
theorem clip_eq (h : p.totalDegree ≤ D) : clip D p = p := by
  refine Eq.trans ?_ (sum_homogeneousComponent p)
  symm
  exact sum_subset (range_mono (Nat.succ_le_succ h)) (fun i _ hi =>
    homogeneousComponent_eq_zero i p (le_of_not_gt fun e => hi (mem_range.mpr e)))

omit [Fintype σ] in
theorem clip_coeff (v : σ →₀ ℕ) (f : MvPolynomial σ K) :
    (clip D f).coeff v = if v.degree ≤ D then f.coeff v else 0 := by
  simp only [clip,coeff_sum,coeff_homogeneousComponent,sum_ite_eq,mem_range,Nat.lt_succ_iff]

theorem expansion (D : ℕ) (f : MvPolynomial σ K) :
    clip D f = ∑ j : Window σ D, C (vector D f j) * monomial j.1 1 := by
  ext1 v
  simp only [clip_coeff,coeff_sum,C_mul_monomial,mul_one,coeff_monomial]
  by_cases h : v.degree ≤ D
  · let j : Window σ D := ⟨v,h⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem j (mem_univ _)]
    · simp [j,vector]
    · intro i _ hi
      exact ite_eq_right (fun e => hi (Subtype.ext e))
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    exact fun j _ => ite_eq_right fun e : j.val = v => h (e ▸ j.2)

omit [Fintype σ] in
theorem degree_map (f : F →+* K) (p : MvPolynomial σ F) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  rw [totalDegree,support_map_of_injective p f.injective]
  rfl

end Model
end TensorFrontier
