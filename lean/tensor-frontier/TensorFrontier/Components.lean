import TensorFrontier.ClosedSum
import OAI.Computability.VPVNP.PolynomialBounds

/-! # Degree projections and families of independently approximated components -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
open OAI.Computability.BorderVNP
namespace Model
variable {F K σ τ : Type} [Field F] [Field K] [Fintype σ] [Fintype τ]
  {m : Model} {s t d D : ℕ} {p : MvPolynomial σ F}


theorem computes.border (h : m.computes s p) (d : ℕ) : m.border d s p :=
  degreeBorderAtMost_of_exact_map (h.map (algebraMap F (AlgebraicClosure F)))

theorem through.border (h : m.through D s p) (le : d ≤ D) : m.border d s p := by
  let r (i : DegreeMonomial σ d) : Window σ D := ⟨i.1,i.2.le.trans le⟩
  let f (i : DegreeMonomial σ d) : MvPolynomial (Window σ D) (AlgebraicClosure F) := X (r i)
  have eq (g : MvPolynomial σ (AlgebraicClosure F)) :
      (fun i => eval (vector D g) (f i)) = coeffVector d g := by
    funext i;exact eval_X _
  unfold Model.border DegreeBorderAtMost degreeModelClosure
  rw [← eq]
  apply imageClosure_mono _ (imageClosure_polynomial h f)
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  exact ⟨q,hq,(eq _).symm⟩

theorem border.homogeneous (h : m.border d s p)
    (hp : ∀ v, p.coeff v ≠ 0 → v.degree = d) (D : ℕ) :
    m.through D (2+3*simBound (Fintype.card σ) (singleCost s d)) p := by
  let f := algebraMap F (AlgebraicClosure F)
  have eq : homogeneousComponent d (MvPolynomial.map f p) = MvPolynomial.map f p := by
    ext1 v
    rw [coeff_homogeneousComponent,coeff_map]
    split
    · rfl
    · next ne =>
      have z := not_ne_iff.mp (mt (hp v) ne)
      rw [z,map_zero]
  have l := h.component (W := D) le_rfl
  rw [eq] at l
  apply imageClosure_mono _ l
  exact Set.image_mono fun _ h => realize h

open PolynomiallyBounded
variable {v z b : ℕ → ℕ}

theorem single_poly (sz : PolynomiallyBounded z) (deg : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => singleCost (z n) (b n)) :=
  ((sz.add (const 2)).mul (((const 2).mul sz).add (const 3))).add
    (((const 2).mul ((deg.add (const 1)).pow 2)).mul sz)

theorem sim_poly (var : PolynomiallyBounded v) (sz : PolynomiallyBounded z) :
    PolynomiallyBounded (fun n => simBound (v n) (z n)) := by
  have r := ((var.add (const 1)).pow 2).mul (const 4)
  exact (sz.mul ((r.add r).add (const 1))).add r

theorem component_poly (var : PolynomiallyBounded v) (sz : PolynomiallyBounded z)
    (deg : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => componentCost (v n) (z n) (b n)) :=
  (const 2).add ((const 3).mul ((deg.add (const 1)).mul
    ((sim_poly var (single_poly sz deg)).add (const 1))))

end Model
end TensorFrontier
