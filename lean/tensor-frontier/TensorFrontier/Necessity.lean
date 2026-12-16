import TensorFrontier.Signed
import TensorFrontier.Exclusion

/-!
# Bounded width is necessary for small border complexity

The order of choices is part of the proof. First take the list growth
and the assumed degree and size bounds. Next fix a single hard graph.
Only then choose the width cutoff and the threshold on the host order.
The conclusion is uniform even for families large on a sparse subsequence.
-/
noncomputable section
open Finset OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Hom
variable {F : Type} [Field F]

namespace Signed
variable (P : Signed F) {m : Model} {a L n : ℕ}

variable [CharZero F] {P}

theorem Regime.recover {S : Net} {i : P.T n} {B p : ℕ}
    (h : P.Regime a L n) (fit : P.Fits) (ha : 0 < a) (hl : 1 ≤ L)
    (he : Net.Eligible S (P.G n i) B)
    (short : copiesNeeded S a * B ≤ min (P.G n i).l (P.G n i).r)
    (large : 2*(16*L)+8 ≤ 2^p) (cost : copiesNeeded S a ≤ 2^p)
    (lo : (2^p)^(2*(16*L)+8) ≤ n) (hi : n ≤ (2^p)^(2*(16*L)+8+1)) :
    Recovers S (P.G n) (P.c n) n (P.degree n) (2^p) := by
  rcases h with ⟨rfl,v,hh⟩ | slack
  · exact volume_recovery (P.reduced n) (P.nonzero n) (edge_bound fit n) v he short
      (by omega : 8 ≤ 16*L) large cost (hh.scaled hl (by omega) hi) lo
  · exact slack_recovery (P.reduced n) (P.nonzero n) (edge_bound fit n) slack ha he short cost
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans lo)

theorem necessity (eu : State.EuclideanInput F) (ex : Exclusion m)
    (ha : 0 < a) (hl : 1 ≤ L) {R : ℕ} (admissible : ∀ n ≥ R, P.Regime a L n)
    (fit : P.Fits) (dp : PolynomiallyBounded P.degree)
    (easy : P.BorderEasy m) : P.Bounded m := by
  obtain ⟨s,sp,easy⟩ := easy
  obtain ⟨b,B,hB⟩ := absorb (lower_poly sp dp)
  let J := 2*(16*L)+8
  have j : 0 < J := by unfold J; omega
  obtain ⟨G,family,hard⟩ := State.witnesses eu m ((J+1)*b)
  let S : Net := ⟨G,family.regular⟩
  obtain ⟨C,hC⟩ := hard.weighted
  obtain ⟨k,hk⟩ := short_of_width ex family (copiesNeeded S a) (copies_pos S ha)
  obtain ⟨N,hN⟩ := dyadic J (C + copiesNeeded S a + J) j
  apply bounded_of_eventually (k := k) (N := R+B+N+Fintype.card S.V+S.target) fit
  intro n hn i
  by_contra bad
  obtain ⟨t,he,short⟩ := hk _ bad
  obtain ⟨p,big,lo,hi⟩ := hN n (by omega)
  have qn : 2^p ≤ n := (Nat.le_self_pow j.ne' _).trans lo
  have recov := (admissible n (by omega)).recover (S := S) fit ha hl he short
    (show J ≤ 2^p by omega) (by omega) lo hi
  obtain ⟨W,hw,small⟩ := recov.transfer (easy n) le_rfl (by omega) (by omega)
    (by positivity) qn
  apply hC (2^p) (by omega) W hw
  apply small.mono
  rw [pow_mul]
  exact (hB n (by omega)).trans (Nat.pow_le_pow_left hi _)

theorem total_lower (eu : State.EuclideanInput F) (ex : Exclusion m)
    (v : P.Total) (hh : P.WideLists) (dp : PolynomiallyBounded P.degree)
    (easy : P.BorderEasy m) : P.Bounded m := by
  obtain ⟨L,hl,R,h⟩ := hh
  exact necessity eu ex (a := 1) Nat.one_pos hl (R := R)
    (fun n hn => Or.inl ⟨rfl,v n,h n hn⟩) v.fit dp easy

theorem slack_lower (eu : State.EuclideanInput F) (ex : Exclusion m)
    (ha : 0 < a) (v : P.Margin a) (dp : PolynomiallyBounded P.degree)
    (easy : P.BorderEasy m) : P.Bounded m :=
  necessity eu ex ha (L := 1) Nat.one_pos (R := 0)
    (fun n _ => Or.inr (v n)) (v.fit ha) dp easy

end Signed
end TensorFrontier.Hom
