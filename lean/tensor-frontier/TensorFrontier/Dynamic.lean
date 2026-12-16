import TensorFrontier.Cache
import TensorFrontier.OrderPlan
import TensorFrontier.Simulate

/-! # One polynomial size bound for all three decompositions -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

open MvPolynomial
variable {n : ℕ} (K : Type) [Field K]


def dpCost (n d k : ℕ) := 4*n*((n+1)^(k+1)*((n+1)*(d+1)))

theorem vertices (P : Pattern) : Fintype.card P.V = P.l + P.r :=
  Fintype.card_sum

theorem Width.run {b d : ℕ} (h : P.Width m k) (hd : P.deg ≤ d)
    (hn : 0 < n) (bn : n ≤ b) (hl : P.l ≤ b) (hr : P.r ≤ b) :
    Build m ∅ (dpCost b d k) (P.polynomial K n) := by
  let f : P.V → Fin n := fun _ => ⟨0,hn⟩
  rw [← value_full K f]
  have sz : (univ : Finset P.V).card ≤ 2*b := by rw [card_univ,vertices]; omega
  have sn : nodes (univ : Finset P.V) ≤ 4*b := by unfold nodes; omega
  have pl := h.plan
  unfold dpCost
  by_cases form : m = .formula
  · subst m
    apply (formula_upper K pl f).relax
    unfold depthCost
    exact Nat.mul_le_mul sn (Nat.mul_le_mul
      ((Nat.pow_le_pow_left (Nat.succ_le_succ bn) k).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)))
      ((Nat.succ_le_succ hd).trans (Nat.le_mul_of_pos_left _ (by omega))))
  have h' := store K form hn pl (by simp [boundary]) ∅ 0 (value K univ f)
    (Build.given (Or.inr ⟨f,rfl⟩))
  rw [add_zero] at h'
  exact h'.relax (Nat.mul_le_mul sn (Nat.mul_le_mul
    (Nat.pow_le_pow_left (by omega : n ≤ b+1) _)
    (Nat.mul_le_mul (Nat.succ_le_succ bn) (Nat.succ_le_succ hd))))

theorem zero_host (P : Pattern) (m : Model) :
    Build m ∅ 0 (P.polynomial K 0) := by
  rcases isEmpty_or_nonempty P.E with e|e
  · have : IsEmpty P.L := ⟨fun x => isEmptyElim (P.left_surj x).choose⟩
    have : IsEmpty P.R := ⟨fun x => isEmptyElim (P.right_surj x).choose⟩
    have h : P.polynomial K 0 = 1 := by simp [polynomial,hom]
    rw [h];exact .unit _
  · have : IsEmpty (P.L → Fin 0) := ⟨fun f => Fin.elim0 (f (P.left e.some))⟩
    have h : P.polynomial K 0 = 0 := by simp [polynomial,hom]
    rw [h];exact .nil _

theorem Width.build {d : ℕ} (h : P.Width m k) (hd : P.deg ≤ d)
    (hl : P.l ≤ n) (hr : P.r ≤ n) :
    Build m ∅ (dpCost n d k) (P.polynomial K n) := by
  cases n with
  | zero => exact (P.zero_host K m).relax (Nat.zero_le _)
  | succ n => exact h.run K hd (by omega) le_rfl hl hr

theorem Width.free {d : ℕ} (h : P.Width m k) (hd : 0 < n → P.deg ≤ d) :
    Build m ∅ (dpCost (n+d) d k) (P.polynomial K n) := by
  cases n with
  | zero => exact (P.zero_host K m).relax (Nat.zero_le _)
  | succ n =>
    have bound := hd (Nat.succ_pos _)
    have hl : P.l ≤ P.deg := Fintype.card_le_of_surjective _ P.left_surj
    have hr : P.r ≤ P.deg := Fintype.card_le_of_surjective _ P.right_surj
    exact h.run K bound (by omega) (by omega) (by omega) (by omega)

end Pattern

variable {T K : Type} [Fintype T] [Field K] {G : T → Pattern} {c : T → K}
    {k n d : ℕ} {m : Model}

def sumCost (n h d k : ℕ) := 2+3*(h*(Pattern.dpCost n d k+1+1))

theorem width_upper (width : ∀ i, (G i).Width m k) (deg : ∀ i, (G i).deg ≤ d)
    (fit : ∀ i, (G i).l ≤ n ∧ (G i).r ≤ n) :
    m.computes (sumCost n (Fintype.card T) d k) (source G c n) := by
  unfold sumCost source
  rw [← card_univ]
  apply Model.realize
  apply Build.sum
  intro i _
  rw [mul_comm]
  exact Build.scale _ ((width i).build K (deg i) (fit i).1 (fit i).2)

end TensorFrontier.Hom
