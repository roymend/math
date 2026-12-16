import TensorFrontier.UniformSlots

/-!
# The colored r-uniform clique polynomial

There is one variable per r-subset of colors and tuple of letters
on it. Each transversal contributes its own squarefree monomial.
All coefficients may be chosen freely, including zero.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust

variable {k q n s t d r c L W Q : ℕ} {F K I H σ : Type} [Field F] [Field K]

def support (w : Word k q → K) := univ.filter fun x => w x ≠ 0

theorem supported (w : Word k q → K) (x : Word k q) : x ∈ support w ↔ w x ≠ 0 := by
  simp [support]

theorem change_field {ι : F →+* K} (w : Word k q → F) :
    map ι (polynomial r w) = polynomial r (ι ∘ w) := by
  simp [polynomial]

theorem map_support (ι : F →+* K) (w : Word k q → F) :
    support (ι ∘ w) = support w := by ext x;simp [supported]

theorem data_inj (hr : 2 ≤ r) (hk : r ≤ k) :
    Function.Injective (fun x : Word k q => fun h : Slot k r => restrictTo x h) := by
  intro x y e
  funext i
  obtain ⟨h,hi,_⟩ := pair hr hk i i
  exact congrFun (congrFun e h) ⟨i,hi⟩

def index (r : ℕ) (x : Word k q) : DegreeMonomial (Variable k r q) (Fintype.card (Slot k r)) :=
  ⟨slotExponent (τ := fun h => Entry h q) (restrictTo x) univ,by
    simpa [Finsupp.degree_eq_weight_one] using
      degree_slotExponent (τ := fun h : Slot k r => Entry h q) (restrictTo x) univ⟩

theorem prod_letters {τ : H → Type} (L : ∀ h, τ h) (S : Finset H) :
    (∏ h ∈ S, X ⟨h,L h⟩ : MvPolynomial (Σ h, τ h) K) = monomial (slotExponent L S) 1 := by
  rw [slotExponent,monomial_sum_one]
  rfl

theorem expansion (r : ℕ) (w : Word k q → K) :
    polynomial r w = ∑ x, monomial (index r x).val (w x) := by
  unfold polynomial
  refine sum_congr rfl fun x _ => ?_
  rw [prod_letters,C_mul_monomial,mul_one]
  rfl

theorem read_coeff (hr : 2 ≤ r) (hk : r ≤ k) (w : Word k q → K) (x : Word k q) :
    coeffVector _ (polynomial r w) (index r x) = w x := by
  have inj : Function.Injective (fun y : Word k q => (index r y).val) :=
    slotExponent_univ_injective.comp (data_inj hr hk)
  rw [coeffVector,expansion,coeff_sum]
  simp [coeff_monomial,inj.eq_iff]

theorem at_slot (x : Word k q) (h : Slot k r) :
    (⟨h,restrictTo x h⟩ : Variable k r q) ∈ (index r x).val.support := by
  simp [Finsupp.mem_support_iff,index,slotExponent_apply]

theorem components {o : I → Slot k r} (w : Word k q → K)
    (A : Tables K (Variable k r q) o t) (ha : ∀ v, A.slot v = v.1) (y : I → Fin t) :
    A.part univ (polynomial r w) y =
      ∑ x, w x * ∏ h : Slot k r, A.entry ⟨h,restrictTo x h⟩ y := by
  unfold Tables.part slotCoeff polynomial
  rw [map_sum,coeff_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul,aeval_C,map_prod]
  simp only [aeval_X,Tables.subst,ha,prod_mul_distrib]
  rw [← map_prod,prod_letters,algebraMap_eq,coeff_C_mul,coeff_C_mul]
  simp [coeff_monomial]


end TensorFrontier.Robust
