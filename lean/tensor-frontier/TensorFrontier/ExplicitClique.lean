import TensorFrontier.OrdinaryClique
import TensorFrontier.Separation

/-! # An explicit clique parameter defeating a prescribed exponent -/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP
open scoped Classical BigOperators
namespace TensorFrontier.Rainbow
open Robust

variable {k n r : ℕ} {F : Type} [Field F] {S E : Finset (Fin n)} {c : Fin n → Fin k}
  {x y : Word k n}

open Filter Param

theorem even_rate (t : ℕ) (ht : 0 < t) :
    (↑(2*t) : ℝ) / Real.sqrt (8*((2*t) ⌈/⌉ 2:ℕ)) = Real.sqrt (2*t) / 2 := by
  have c : (2*t) ⌈/⌉ 2 = t := by rw [Nat.ceilDiv_eq_add_pred_div];omega
  rw [c]
  push_cast
  rw [show 8*(t:ℝ) = 2^2 * (2*t) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  have pos : 0 < Real.sqrt (2*(t:ℝ)) := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2*(t:ℝ))]

def parameter (b : ℕ) := 4*(b+1)^2

theorem rate (b : ℕ) :
    (parameter b:ℝ) / Real.sqrt (8*(parameter b ⌈/⌉ 2:ℕ)) = (b:ℝ)+1 := by
  have eq : parameter b = 2*(2*(b+1)^2) := by unfold parameter;ring
  rw [eq,even_rate _ (by positivity)]
  push_cast
  rw [show 2*((2:ℝ)*(b+1)^2) = (2*(b+1))^2 by ring,Real.sqrt_sq (by positivity)]
  ring

/-- Even arbitrary fixed multiplicative overhead is allowed. -/
theorem explicit (flats : Flats F) (b a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Finset (Fin n) → F, (∀ S, S.card = parameter b → w S ≠ 0) →
      ¬ Model.circuit.border (Clique.deg (parameter b)) (a*n^b) (Clique.weighted (parameter b) w) := by
  have hk : 2 ≤ parameter b := by
    have : 0 < (b+1)^2 := by positivity
    unfold parameter
    omega
  have high := ordinary flats hk (by positivity : 0 ≤ (b:ℝ)+1/2) (by rw [rate];linarith)
  filter_upwards [high,absorbed a (by linarith : (b:ℝ) < (b:ℝ)+1/2)] with n h g
  intro w live
  exact h w live _ (by rw [Nat.cast_mul,Nat.cast_pow];simpa using g)

theorem slopes (flats : Flats F) (b : ℕ) :
    Clique.Lower F .circuit (parameter b) b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (explicit flats b 1)
  exact ⟨N,fun n hn => by simpa using hN n hn⟩

/-- A second proof of the parameterized lower bound using the triangle estimate. -/
theorem not_fixed_parameter (flats : Flats F) : Clique.family F ∉ VFPT F := by
  rintro ⟨f,p,hp,small⟩
  obtain ⟨b,B,hB⟩ := Hom.absorb hp
  let k := parameter b
  obtain ⟨N,hN⟩ := eventually_atTop.mp (explicit flats b (f k))
  apply hN (N+B) (by omega) (fun _ => 1) (fun _ _ => one_ne_zero)
  apply Model.computes.border
  change circuitSize (Clique.poly F (N+B) k) ≤ f k * (N+B)^b
  rw [← Clique.family_value]
  exact (small _ _).trans (Nat.mul_le_mul_left _ (hB _ (by omega)))

theorem separation (flats : Flats F) : VFPT F ⊂ VW F 1 :=
  ⟨inclusion F 1,fun sub => not_fixed_parameter flats (sub (Clique.member F))⟩

end TensorFrontier.Rainbow
