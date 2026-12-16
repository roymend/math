import PrimeBounds.Arrays

/-! # The exact price of a product of independent wires -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]

variable {n : ℕ} [Nonempty X] [Fintype A] [Nonempty A]

def wiresAt (p q : Fin n → X) : View X (Fin n → A × A) :=
  fun x a b => ∀ i, v₂ (p i) (q i) x (a i) (b i)

def productWires (r : Fin n → A × A) : K := ∏ i, wire (r i)

omit [Fintype A] in
theorem product_ne : (productWires : (Fin n → A × A) → K) ≠ 0 := by
  intro h
  let a := Classical.arbitrary A
  have hh := congrFun h (fun _ => (a,a))
  simp [productWires,wire] at hh

def firstPair (A : Type) : (Fin 1 → A × A) ≃ A × A where
  toFun r := r 0
  invFun p _ := p
  left_inv r := by funext i; fin_cases i; rfl
  right_inv _ := rfl

theorem many_wires (P : SpectralPlacementPrices K X) (p q : Fin (n+1) → X)
    (h : ∀ i, dist (p i) (q i) = 2) :
    Table P (wiresAt p q) (productWires (A:=A)) ((n+1:ℕ) * (2 * fee A)) := by
  induction n with
  | zero =>
    have ht := (wireTable P (p 0) (q 0) A).relabel (firstPair A)
    rw [h] at ht
    rw [show ((0+1:ℕ):ℝ) = 1 by norm_num,one_mul]
    exact ht.as (by intro x a b; simp [wiresAt,firstPair]) (by intro r; simp [productWires,firstPair])
  | succ n ih =>
    have hr := ih (p ∘ Fin.succ) (q ∘ Fin.succ) (fun i => h _)
    have hl := wireTable P (p 0) (q 0) A
    rw [h] at hl
    have ht := (hl.pair hr wire_ne product_ne).relabel
      (Fin.consEquiv (fun _ : Fin (n+1+1) => A × A)).symm
    rw [show ((n+1+1:ℕ):ℝ) * (2 * fee A) =
      2 * fee A + ((n+1:ℕ):ℝ) * (2 * fee A) by push_cast; ring]
    apply ht.as
    · intro x a b
      rw [wiresAt,Fin.forall_fin_succ]
      rfl
    · intro a
      change wire (a 0) * (∏ i, wire (a (Fin.succ i))) = ∏ i, wire (a i)
      exact (Fin.prod_univ_succ (fun i => (wire (a i) : K))).symm
end PrimeBounds
