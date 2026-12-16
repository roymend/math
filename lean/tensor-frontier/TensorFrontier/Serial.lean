import TensorFrontier.MarkerCode
import TensorFrontier.WireChanges
import TensorFrontier.Isolation

/-!
# An interpolation cost polynomial of absolute degree four

Three scalar tests suffice regardless of the size of the fixed witness.
We use a mixed radix and bound the cost even on invalid assignments.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)

def pack (d v k m : ℕ) := v + (d*d+1) * (k + (d+1) * m)

theorem pack_test {d v k m v' k' m' : ℕ} (hv : v ≤ d*d) (hv' : v' ≤ d*d)
    (hk : k ≤ d) (hk' : k' ≤ d) :
    pack d v k m = pack d v' k' m' ↔ v = v' ∧ k = k' ∧ m = m' := by
  refine ⟨fun e => ?_,by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  unfold pack at e
  have h := congrArg (· % (d*d+1)) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hv),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hv')] at h
  subst v'
  have f := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel e)
  have g := congrArg (· % (d+1)) f
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk')] at g
  subst k'
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel f)⟩

def limit (S : Net) (d : ℕ) := (d*d+1) * ((d+1)*(d*2*S.target+1))

theorem limit_le (S : Net) (d : ℕ) : limit S d ≤ (2*S.target+1)*(d+1)^4 := by
  calc
    _ ≤ (d+1)^2 * ((d+1)*((d+1)*(2*S.target+1))) :=
      Nat.mul_le_mul (by nlinarith)
        (Nat.mul_le_mul_left _ (by nlinarith))
    _ = _ := by ring

def toll (d : ℕ) (w : D.Hist) (l r : D.Base) (o : Option D.S.E) :=
  pack d (w (D.record l r o)) (if o ≠ none then 1 else 0)
    (D.S.weightAt (D.role l) o + D.S.weightAt (D.role r) o)

variable {P : Pattern} (d : ℕ) (w : D.Hist) (x : P.V → D.Base) (a : D.S.Act P)

def cost := ∑ e, D.toll d w (x (.inl (P.left e))) (x (.inr (P.right e))) (a e)

def goal (k : ℕ) := pack d (score w w) k D.S.target

theorem cost_eq : D.cost d w x a = pack d (score w (D.hist x a)) (steps a)
    (D.S.code (marks (D.roles x) a)) := by
  have sc : score w (D.hist x a) = ∑ i, w (D.ink x a i) := by
    rw [sum_tally,score,hist]
    apply sum_congr rfl
    intro j _
    rw [smul_eq_mul,mul_comm]
  have st : steps a = ∑ i, if a i ≠ none then 1 else 0 := by rw [← sum_filter]; simp [steps]
  rw [sc,st,← weight_sum,Fintype.sum_prod_type]
  simp only [cost,toll,pack,ink,Fintype.sum_bool,Pattern.left_flag,Pattern.right_flag,
    roles,Function.comp_apply,← mul_sum,sum_add_distrib]
  ring

theorem score_le (hd : P.deg ≤ d) (hw : ∀ j, w j ≤ d) :
    score w (D.hist x a) ≤ d*d :=
  score_bound hw (by rw [hist,tally_total]; exact hd)

theorem steps_le (hd : P.deg ≤ d) : steps a ≤ d :=
  (card_filter_le _ _).trans (card_univ.trans_le hd)

theorem cost_lt (hd : P.deg ≤ d) (hw : ∀ j, w j ≤ d) :
    D.cost d w x a < limit D.S d := by
  have sc := D.score_le d w x a hd hw
  have st := D.steps_le d a hd
  have co := (code_le (D.roles x) a).trans
    (Nat.mul_le_mul_right D.S.target (Nat.mul_le_mul_right 2 hd))
  rw [cost_eq]
  apply lt_of_le_of_lt
    (show _ ≤ pack d (d*d) d (d*2*D.S.target) from
      Nat.add_le_add sc (Nat.mul_le_mul_left _
        (Nat.add_le_add st (Nat.mul_le_mul_left _ co))))
  rw [← Nat.succ_le_iff]
  exact le_of_eq (by rw [Nat.succ_eq_add_one]; unfold pack limit; ring)

theorem test (hd : P.deg ≤ d) (hw : ∀ j, w j ≤ d) (hs : score w w ≤ d*d)
    {k : ℕ} (hk : k ≤ d) :
    D.cost d w x a = D.goal d w k ↔
      score w (D.hist x a) = score w w ∧ steps a = k ∧ ∀ p, marks (D.roles x) a p = 1 := by
  rw [cost_eq,goal,pack_test (D.score_le d w x a hd hw) hs (D.steps_le d a hd) hk,
    code_test]

end Kit
end TensorFrontier.Hom
