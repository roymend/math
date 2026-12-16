import TensorFrontier.PortEvaluation

/-! # Linearity on exactly the source degree, including arbitrary specializations -/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {F K I H σ : Type} [Field F] [Field K] {t s d : ℕ}
  {o : I → H} {U V S T : Finset H} {p q : MvPolynomial σ K}

namespace Tables
variable (A : Tables K σ o t)

theorem scale (S : Finset H) (c : K) (p : MvPolynomial σ K) (x : I → Fin t) :
    A.part S (C c * p) x = c * A.part S p x := by
  unfold part slotCoeff
  rw [map_mul,aeval_C]
  exact coeff_C_mul _ _ _

theorem vanish (S : Finset H) {m : σ →₀ ℕ} (bad : m.degree ≠ S.card) (a : K) :
    A.part S (monomial m a) = 0 := by
  funext x
  have h := (isHomogeneous_monomial a (rfl : m.degree = _)).aeval (A.subst x)
    (fun i => (isHomogeneous_X K _).C_mul _)
  by_contra ne
  change (aeval (A.subst x) (monomial m a)).coeff (slotExponent (point H) S) ≠ 0 at ne
  have u := h ne
  have e := degree_slotExponent (point H) S
  rw [Finsupp.degree_eq_weight_one] at e
  rw [one_mul] at u
  exact bad (u.symm.trans e)

variable [Fintype H] [Finite σ]

def equation (x : I → Fin t) : MvPolynomial (DegreeMonomial σ (Fintype.card H)) K := by
  let := Fintype.ofFinite (DegreeMonomial σ (Fintype.card H))
  exact ∑ m, X m * C (A.part univ (monomial m.val 1) x)

theorem evaluate (p : MvPolynomial σ K) (x : I → Fin t) :
    eval (coeffVector (Fintype.card H) p) (A.equation x) = A.part univ p x := by
  let := Fintype.ofFinite (DegreeMonomial σ (Fintype.card H))
  induction p using MvPolynomial.induction_on' with
  | add p q l r =>
    rw [plus,Pi.add_apply,← l,← r]
    simp [equation,coeffVector,add_mul,sum_add_distrib]
  | monomial m a =>
    simp only [equation,map_sum,map_mul,eval_X,eval_C,coeffVector,coeff_monomial]
    by_cases he : m.degree = Fintype.card H
    · let i : DegreeMonomial σ (Fintype.card H) := ⟨m,he⟩
      rw [sum_eq_single i]
      · simp only [i,ite_true]
        rw [← scale,C_mul_monomial,mul_one]
      · intro j _ hj
        have : m ≠ j.val := fun h => hj (Subtype.ext h.symm)
        simp [this]
      · simp
    · rw [vanish A _ (by simpa using he : m.degree ≠ (univ : Finset H).card)]
      apply sum_eq_zero
      intro j _
      have : m ≠ j.val := fun h => he (h.symm ▸ j.property)
      simp [this]

theorem transfer (Z : Set (Values K I t))
    (exactInputs : ∀ p, circuitSize p ≤ s → A.part univ p ∈ Z)
    (h : coeffVector (Fintype.card H) p ∈ degreeModelClosure
      (fun u f => circuitSize f ≤ u) (Fintype.card H) s) :
    A.part univ p ∈ imageClosure Z := by
  have eq (f : MvPolynomial σ K) :
      (fun x => eval (coeffVector (Fintype.card H) f) (A.equation x)) = A.part univ f :=
    funext (A.evaluate f)
  rw [← eq]
  apply imageClosure_mono _ (imageClosure_polynomial h A.equation)
  rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
  change (fun x => eval (coeffVector (Fintype.card H) f) (A.equation x)) ∈ Z
  rw [eq]
  exact exactInputs f hf

end Tables

end TensorFrontier.Robust
