import TensorFrontier.MatchingCost
import TensorFrontier.ExplicitClique

/-!
# Large matchings rule out small ordinary arithmetic circuits

The number of unused rows and the number of unused columns can both
be sublinear. It suffices that the host and the degree are bounded
by a fixed power of the smaller of the two amounts of slack. No
monotonicity assumption on patterns or sizes is necessary.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj


open OAI.Computability.VPVNP PolynomiallyBounded MvPolynomial Robust Rainbow
variable {F : Type} [Field F] [CharZero F]

omit [CharZero F] in
theorem hard_target (flats : Flats F) (b : ℕ) :
    ∃ N, ∀ q ≥ N, ∀ w : Word (parameter b) q → F, (∀ x, w x ≠ 0) →
      ∀ s ≤ q^b, ¬ Model.circuit.border (Fintype.card (Slot (parameter b) 2)) s
        (Robust.polynomial 2 w) := by
  have hk : 2 ≤ parameter b := by
    have : 0 < (b+1)^2 := by positivity
    unfold parameter
    omega
  obtain ⟨N,hn⟩ := robust flats le_rfl hk
    (by exact_mod_cast (show 0 < parameter b by omega) : 0 < (parameter b : ℝ))
    (by positivity : 0 ≤ (b:ℝ)) (by rw [rate];linarith)
  refine ⟨N,fun q hq w live s sz => hn q hq w ?_ s ?_⟩
  · simp [Robust.support,live,Word,Real.rpow_natCast]
  · rw [Real.rpow_natCast]
    exact_mod_cast sz

/-- A finite version with a separate degree bound, also valid for
parallel edge occurrences. -/
theorem lower (flats : Flats F) (p a b : ℕ) :
    ∃ K N, ∀ g ≥ N, ∀ (n m : ℕ) (G : Pattern) (c : F), c ≠ 0 →
      G.l + g ≤ n → G.r + g ≤ m → n + m ≤ g^p → G.deg ≤ g^p →
      Matching G K → ¬ Model.circuit.border G.deg (a*(n+m)^b) (C c * poly G F n m) := by
  have h := PolynomiallyBounded.id.pow (3*p)
  obtain ⟨B,L,hL⟩ := absorb (estimate_poly h ((const a).mul (h.pow b)))
  let k := parameter B
  obtain ⟨M,hM⟩ := hard_target flats B
  obtain ⟨N,hN⟩ := dyadic 2 (max (max (max M L) (threshold k)) (Sq k * k)) (by decide)
  refine ⟨Sq k,N,?_⟩
  intro g hg n m G c hc l r size deg matching easy
  obtain ⟨i,hi,lo,hi'⟩ := hN g hg
  simp only [max_le_iff] at hi
  let q := 2^i
  have : NeZero q := ⟨by dsimp [q];positivity⟩
  have room : Sq k * Fintype.card (Label k q) ≤ g := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← mul_assoc]
    exact (Nat.mul_le_mul_right q hi.2).trans (by simpa [q,pow_two] using lo)
  have limit : g^p ≤ q^(3*p) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hi' _
  have mx := size.trans limit
  obtain ⟨w,live,small⟩ := extract hc matching
    ((Nat.add_le_add_left room _).trans l) ((Nat.add_le_add_left room _).trans r)
    hi.1.2 mx (deg.trans limit) (Nat.mul_le_mul_left a (Nat.pow_le_pow_left mx b)) easy
  exact hM q hi.1.1.1 w live _ (hL q hi.1.1.2) small

/-- Uniform thresholds for simple patterns. For any fixed positive
power of host size one may take an integer p at least its reciprocal. -/
theorem simple_lower (flats : Flats F) (p a b : ℕ) :
    ∃ K N, ∀ g ≥ N, ∀ (n m : ℕ) (G : Pattern) (c : F), c ≠ 0 →
      Simple G → G.l + g ≤ n → G.r + g ≤ m → n + m ≤ g^p →
      Matching G K → ¬ Model.circuit.border G.deg (a*(n+m)^b) (C c * poly G F n m) := by
  obtain ⟨K,N,h⟩ := lower flats (p*2) a b
  refine ⟨K,N,fun g hg n m G c hc simple l r size => h g hg n m G c hc l r ?_ ?_⟩
  · rw [pow_mul,pow_two]
    exact size.trans (Nat.le_mul_self _)
  · rw [pow_mul,pow_two]
    exact simple.degree.trans (Nat.mul_le_mul (by omega) (by omega))


end TensorFrontier.Hom.Inj
