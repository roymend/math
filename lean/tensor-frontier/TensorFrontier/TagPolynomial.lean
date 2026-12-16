import TensorFrontier.Events
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

/-!
# Tag polynomials indexed by the history and the left-end assignment

The extra label will be ignored in one specialization and will carry an
independent separator matrix in the other. The action shifts only the
base color and hence acts by a permutation of the tag variables.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)
open MvPolynomial
variable {K T : Type} [Field K] [Fintype T] {G : T → Pattern} {k : ℕ}

variable {P : Pattern}

def tagProduct (K : Type) [Field K] (x : P.V → D.Base) (z : P.V → Fin D.extra) :
    MvPolynomial D.Tags K := ∏ e, X (D.tag x z e)

def tagSum (K : Type) [Field K] (x : P.V → D.Base) : MvPolynomial D.Tags K :=
  ∑ z, D.tagProduct K x z

def contribution (c : T → K) (p : D.Pool G k) : MvPolynomial D.Tags K :=
  C (c p.1 * (D.mult p : K)) * D.tagSum K p.2.val.1

def fiber (G : T → Pattern) (k : ℕ) (w : D.Hist) (b : D.Shifts) : Finset (D.Pool G k) :=
  univ.filter fun p => D.history p = w ∧ D.assignment p = b

theorem mem_fiber (p : D.Pool G k) (w : D.Hist) (b : D.Shifts) :
    p ∈ D.fiber G k w b ↔ D.history p = w ∧ D.assignment p = b := by simp [fiber]

def coefficient (G : T → Pattern) (c : T → K) (k : ℕ) (w : D.Hist) (b : D.Shifts) :
    MvPolynomial D.Tags K := ∑ p ∈ D.fiber G k w b, D.contribution c p

def live (G : T → Pattern) (c : T → K) (k : ℕ) (w : D.Hist) :=
  ∃ b, D.coefficient G c k w b ≠ 0

def shiftTags (g : D.Shifts) : D.Tags ≃ D.Tags :=
  let f := (D.translation g).prodCongr (Equiv.refl (Fin D.extra))
  f.prodCongr f

omit [Fintype T] in
theorem action_contribution (c : T → K) (g : D.Shifts) (p : D.Pool G k) :
    rename (D.shiftTags g) (D.contribution c p) = D.contribution c (D.act g G k p) := by
  rw [contribution,contribution,D.act_mult,map_mul,rename_C]
  simp only [tagSum,tagProduct,map_sum,map_prod,rename_X]
  rfl

theorem relabel (G : T → Pattern) (c : T → K) (k : ℕ) (w : D.Hist) (b g : D.Shifts) :
    rename (D.shiftTags g) (D.coefficient G c k w b) = D.coefficient G c k w (b + g) := by
  rw [coefficient,coefficient,fiber,fiber,sum_filter,sum_filter,map_sum,
    ← (D.act g G k).sum_comp (fun p =>
      if D.history p = w ∧ D.assignment p = b + g then D.contribution c p else 0)]
  apply sum_congr rfl
  intro p _
  simp only [D.act_history,D.act_assignment,add_left_inj]
  split <;> simp only [map_zero,D.action_contribution]

theorem simultaneous [CharZero K] {c : T → K} {w : D.Hist} (h : D.live G c k w) :
    ∃ t : D.Tags → K, ∀ b, eval t (D.coefficient G c k w b) ≠ 0 := by
  obtain ⟨b,hb⟩ := h
  have every (a : D.Shifts) : D.coefficient G c k w a ≠ 0 := by
    have e := D.relabel G c k w b (a-b)
    rw [add_sub_cancel] at e
    rw [← e]
    exact (map_ne_zero_iff _ (rename_injective _ (D.shiftTags (a-b)).injective)).mpr hb
  have prod : (∏ a, D.coefficient G c k w a) ≠ 0 := prod_ne_zero_iff.mpr (fun a _ => every a)
  by_contra! no
  apply prod
  apply MvPolynomial.funext
  intro t
  obtain ⟨a,ha⟩ := no t
  rw [map_zero,map_prod]
  exact prod_eq_zero (mem_univ a) ha

end Kit
end TensorFrontier.Hom
