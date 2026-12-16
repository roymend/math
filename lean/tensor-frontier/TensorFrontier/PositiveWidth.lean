import TensorFrontier.Positive

/-!
# Width classifications without a bound on pattern order

The hypothesis on the coefficients holds for a single nonzero
coefficient, and more generally if every nonempty sum with positive
integer multiplicities is nonzero. There is no host-size restriction
on either side of a pattern.
-/
noncomputable section
open Finset OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom
variable {F : Type} [Field F]

open PolynomiallyBounded
variable {T : Type} [Fintype T] {G : T → Pattern} {c : T → F}
  {d k n : ℕ} {m : Model}

theorem unrestricted_upper (width : ∀ i, (G i).Width m k)
    (deg : 0 < n → ∀ i, (G i).deg ≤ d) :
    m.computes (sumCost (n+d) (Fintype.card T) d k) (source G c n) := by
  unfold sumCost source
  rw [← card_univ]
  apply Model.realize
  apply Build.sum
  intro i _
  rw [mul_comm]
  exact Build.scale _ ((width i).free F (fun hn => deg hn i))

theorem upper_large_poly {d h : ℕ → ℕ} (hp : PolynomiallyBounded h)
    (dp : PolynomiallyBounded d) (k : ℕ) :
    PolynomiallyBounded (fun n => sumCost (n+d n) (h n) (d n) k) := by
  have r := PolynomiallyBounded.id.add dp
  have t := ((const 4).mul r).mul
    (((r.add (const 1)).pow (k+1)).mul ((r.add (const 1)).mul (dp.add (const 1))))
  exact (const 2).add ((const 3).mul (hp.mul ((t.add (const 1)).add (const 1))))

namespace Signed
variable {P : Signed F}

theorem bounded_tail {N : ℕ} (h : ∀ n ≥ N, ∀ i, (P.G n i).Width m k) :
    P.Bounded m := by
  let top (n) := univ.sup (fun i => Fintype.card (P.G n i).V)
  refine ⟨max k ((range N).sup top),fun n i => ?_⟩
  by_cases big : N ≤ n
  · exact (h n big i).larger (le_max_left ..)
  apply ((P.G n i).trivialWidth m).larger
  have upper : Fintype.card (P.G n i).V ≤ top n := le_sup (f := fun i =>
    Fintype.card (P.G n i).V) (mem_univ i)
  exact upper.trans ((le_sup (f := top) (mem_range.mpr (by omega : n < N))).trans (le_max_right ..))

theorem Bounded.unrestricted (h : P.Bounded m) (nc : ∀ n, NoCancellation (P.c n))
    (dp : PolynomiallyBounded P.degree) (hp : PolynomiallyBounded P.count) :
    P.Easy m := by
  obtain ⟨k,w⟩ := h
  exact ⟨_,upper_large_poly hp dp k,fun n => unrestricted_upper (w n)
    (fun hn i => (nc n).degree hn i)⟩

variable [CharZero F]

theorem positive_lower (eu : State.EuclideanInput F) (nc : ∀ n, NoCancellation (P.c n))
    (dp : PolynomiallyBounded P.degree) (easy : P.BorderEasy m) : P.Bounded m := by
  obtain ⟨s,sp,easy⟩ := easy
  obtain ⟨b,B,hB⟩ := absorb (lower_poly sp dp)
  obtain ⟨G,family,hard⟩ := State.witnesses eu m (5*b)
  let S : Net := ⟨G,family.regular⟩
  obtain ⟨C,hC⟩ := hard.weighted
  obtain ⟨k,hk⟩ := short_of_width (exclusion m) family 1 Nat.one_pos
  obtain ⟨N,hN⟩ := dyadic 4 (C + 1 + overhead S) (by decide)
  apply bounded_tail (k := k) (N := B+N+Fintype.card S.V+S.target+1)
  intro n hn i
  by_contra bad
  obtain ⟨t,he,_⟩ := hk _ bad
  obtain ⟨p,big,lo,hi⟩ := hN n (by omega)
  have qn : 2^p ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans lo
  have recov : Recovers S (P.G n) (P.c n) n (P.degree n) (2^p) :=
    recover_positive (nc n) he (fun j => (nc n).degree (by omega) j) (by omega) lo
  obtain ⟨W,hw,small⟩ := recov.transfer (easy n) le_rfl (by omega) (by omega)
    (by positivity) qn
  apply hC (2^p) (by omega) W hw
  apply small.mono
  rw [pow_mul]
  exact (hB n (by omega)).trans (Nat.pow_le_pow_left hi _)

theorem positive_classification (flats : Flats F) (m : Model)
    (nc : ∀ n, NoCancellation (P.c n)) (dp : PolynomiallyBounded P.degree)
    (hp : PolynomiallyBounded P.count) : P.Classification m := by
  have lo := positive_lower (m := m) flats.input nc dp
  have hi := fun h : P.Bounded m => h.unrestricted nc dp hp
  exact ⟨⟨fun h => lo h.border,hi⟩,⟨lo,fun h => (hi h).border⟩⟩

end Signed
end TensorFrontier.Hom
