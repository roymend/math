import TensorFrontier.SaturatedClique
import TensorFrontier.OrbitDegree
import TensorFrontier.MatchingCost

/-! # A circuit cost estimate independent of the target number of colors -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial Robust OAI.Computability.VPVNP PolynomiallyBounded

def estimate (x q z : ℕ) :=
  Model.transferCost (2+3*Model.simBound x (Model.singleCost z x)) x
    (q*((x+1)*(x+1)^4)) (q*q^2)

theorem estimate_poly {u v : ℕ → ℕ} (h : PolynomiallyBounded u)
    (t : PolynomiallyBounded v) : PolynomiallyBounded (fun q => estimate (u q) q (v q)) := by
  have i := PolynomiallyBounded.id
  have r := h.add (const 1)
  have a := (const 2).add ((const 3).mul (Model.sim_poly h (Model.single_poly t h)))
  have b := i.mul (r.mul (r.pow 4))
  have c := Model.sim_poly (i.mul (i.pow 2)) (Model.single_poly a h)
  exact (const 2).add ((const 3).mul (b.mul ((r.mul (c.add (const 1))).add (const 2))))

variable {k q n m x z s : ℕ} {F : Type} [Field F] [CharZero F]

theorem transfer {M : Fin n → Fin m → Bool} (L : Layout M k q)
    (hk : 0 < k) {c : F} (hc : c ≠ 0) (t : Inj.threshold k ≤ q)
    (d : cells (Fin n) (Fin m) ≤ x) (sz : s ≤ z)
    (easy : Model.circuit.border (degree M) s (C c * polynomial M F)) :
    ∃ w : Word k q → F, (∀ y, w y ≠ 0) ∧
      Model.circuit.border (Fintype.card (Robust.Slot k 2))
        (estimate x q z) (Robust.polynomial 2 w) := by
  obtain ⟨w,live,red⟩ := clique_projection L hk hc
  have hom := homogeneous M c
  have prep := easy.homogeneous (fun _ ne => by rw [Finsupp.degree_eq_weight_one];exact hom ne)
    (degree M)
  refine ⟨w,live,(prep.transfer hom.totalDegree_le red _).mono ?_⟩
  simp only [Inj.threshold,max_le_iff] at t
  have deg := (degree_le M).trans d
  obtain ⟨_,j,u⟩ := t
  rw [slot_count]
  change Fintype.card (Fin n × Fin m) ≤ x at d
  unfold estimate Model.transferCost Model.simBound Model.singleCost cost cells
  gcongr

end TensorFrontier.Hom.Inj.Saturated
