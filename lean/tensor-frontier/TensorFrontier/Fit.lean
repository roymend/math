import TensorFrontier.Recover

/-!
# The volume and side-slack alternatives

When the two sides together fit, a short subdivision need not by
itself leave enough room. In the exceptional case *all* eligible
patterns have a small side, so we can use the moment argument.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Net

variable {S : Net} {p q B n a b d : ℕ}
variable {H : ℕ} {K T : Type} [Field K] [Fintype T] {G : T → Pattern}
  {c : T → K} {i : T}


def Volume (G : T → Pattern) (n : ℕ) := ∀ i, (G i).l + (G i).r ≤ n

def Slack (G : T → Pattern) (n a : ℕ) :=
  ∀ i, a * max (G i).l (G i).r + n ≤ a*n

omit [Fintype T] in
theorem Volume.fit (v : Volume G n) (j : T) : (G j).l ≤ n ∧ (G j).r ≤ n := by
  have := v j
  omega

omit [Fintype T] in
theorem Slack.fit (s : Slack G n a) (ha : 0 < a) (j : T) :
    (G j).l ≤ n ∧ (G j).r ≤ n := by
  have le : a * max (G j).l (G j).r ≤ a*n := (Nat.le_add_right ..).trans (s j)
  exact max_le_iff.mp (le_of_mul_le_mul_left le ha)

variable [CharZero K]

theorem slack_recovery (hG : Reduced G) (hc : ∀ j, c j ≠ 0) (hd : ∀ i, (G i).deg ≤ d)
    (s : Slack G n a) (ha : 0 < a)
    (he : Eligible S (G i) B) (short : copiesNeeded S a * B ≤ min (G i).l (G i).r)
    (cost : copiesNeeded S a ≤ 2^p) (room : (2^p)^5 ≤ n) :
    Recovers S G c n d (2^p) := by
  obtain ⟨j,hj,_,_,best⟩ := Kit.maximal_exists S he
  have h := price_le S (short.trans ((min_le_left ..).trans (s.fit ha i).1))
    ((price_small S cost).trans room)
  apply ordinary hG hc hd best hj
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add]
  exact (Nat.add_le_add_left h _).trans (s j)

theorem volume_ordinary (hG : Reduced G) (hc : ∀ j, c j ≠ 0) (hd : ∀ i, (G i).deg ≤ d)
    (v : Volume G n) (he : Eligible S (G i) B)
    (h : copiesNeeded S 1 * B ≤ min (G i).l (G i).r)
    (k : copiesNeeded S 1 * (2^p)^3 ≤ min (G i).l (G i).r) :
    Recovers S G c n d (2^p) := by
  obtain ⟨j,hj,l,r,best⟩ := Kit.maximal_exists S he
  have price := price_le S h k
  rw [one_mul] at price
  apply ordinary hG hc hd best hj
  have := v j
  omega

theorem volume_recovery (hG : Reduced G) (hc : ∀ j, c j ≠ 0) (hd : ∀ i, (G i).deg ≤ d)
    (v : Volume G n) (he : Eligible S (G i) B)
    (short : copiesNeeded S 1 * B ≤ min (G i).l (G i).r)
    (le : 8 ≤ H) (large : 2*H+8 ≤ 2^p) (cost : copiesNeeded S 1 ≤ 2^p)
    (hh : Fintype.card T ≤ 2^((2^p)^(H-1))) (room : (2^p)^(2*H+8) ≤ n) :
    Recovers S G c n d (2^p) := by
  by_cases big : (2^p)^3 ≤ B
  · exact volume_ordinary hG hc hd v he short ((Nat.mul_le_mul_left _ big).trans short)
  by_cases small : ∀ j, Eligible S (G j) B → min (G j).l (G j).r ≤ (2^p)^5
  · exact narrow hG hc hd he small le large cost hh room
  push Not at small
  obtain ⟨j,hj,h⟩ := small
  have k := (price_small S cost).trans h.le
  exact volume_ordinary hG hc hd v hj ((Nat.mul_le_mul_left _ (le_of_not_ge big)).trans k) k

end TensorFrontier.Hom
