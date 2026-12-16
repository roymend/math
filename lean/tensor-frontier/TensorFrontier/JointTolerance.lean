import TensorFrontier.LargeParity

/-!
# Simultaneous relative and additive error on the very same instances

The absolute tolerance is a function of the order of the graph.
The promise requires correctness for the larger of the two intervals.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

open Hardness

def Budget (δ : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → δ n ≤ ε * n

theorem fixed_budget (η : ℝ) : Budget (fun _ => η) := by
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (η / ε)
  exact ⟨N, fun n hn => by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (hN.le.trans (Nat.cast_le.mpr hn))⟩

variable (B : Type) [Fintype B] (F : Type*) [Field F] (m : Measure)
    (adm : Class B) (cmp : Comparison) (ε : ℝ) (δ : ℕ → ℝ)

def Joint : Problem (Symbol (Port B)) := fun w b =>
  ∃ (n : ℕ) (p : Parameter) (K : Network (Fin n × B)), 0 < n ∧
    w = encode p (Hardness.block K) ∧ K.Simple ∧ adm n K ∧
    let price := m.price K F (enumeration _)
    0 ≤ price ∧ ∀ a : ℝ, |a-price| ≤ max (ε * price) (δ (Fintype.card (Fin n × B))) →
      (cmp n a (low p) ↔ b = true)

theorem weaker (w b) (h : Joint B F m adm cmp ε δ w b) :
    Target B F m adm cmp ε w b := by
  obtain ⟨n,p,K,hn,e,s,c,hp,t⟩ := h
  exact ⟨n,p,K,hn,e,s,c,hp,fun a ha => t a (ha.trans (le_max_left _ _))⟩

theorem joint_unique (pos : 0 < ε) : DisjointAnswers (Joint B F m adm cmp ε δ) :=
  fun w b c h k => target_disjoint F m adm cmp pos w b c
    (weaker B F m adm cmp ε δ w b h) (weaker B F m adm cmp ε δ w c k)

theorem strengthen [Nonempty B] {n N : ℕ} {p : Parameter} {b : Bool}
    (K : Network (Fin n × B)) (pos : 0 < ε) (big : N ≤ n)
    (upper : ∀ t : ℕ, N ≤ t → δ t ≤ ε * t)
    (paid : m.price K F (enumeration _) = K.maxCut)
    (h : Target B F m adm cmp ε (encode p (Hardness.block K)) b) :
    Joint B F m adm cmp ε δ (encode p (Hardness.block K)) b := by
  obtain ⟨k,q,H,hk,e,s,c,hp,t⟩ := h
  obtain ⟨rfl,rfl⟩ := matching e.symm
  have eq := block_inj _ _ (matching_data e)
  subst H
  refine ⟨_,_,K,hk,rfl,s,c,hp,?_⟩
  have ord : N ≤ Fintype.card (Fin k × B) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact big.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have limit := (upper _ ord).trans (mul_le_mul_of_nonneg_left K.dense pos.le)
  rw [← paid] at limit
  rw [max_eq_left limit]
  exact t

end TensorFrontier.Cubic.Parity
