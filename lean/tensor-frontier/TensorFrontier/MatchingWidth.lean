import TensorFrontier.ParityBoards

/-!
# Lower bounds for counting width with arbitrary growing slack

For k colors the proof needs k² independent edges and k³ 2ᵏ
unused positions on each side. This is an instance-wise statement
about rational weighted matrices. It uses no circuit lower bound.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj

open Parity MvPolynomial
variable {G : Pattern} {d k n m : ℕ}

theorem width_obstruction (room : d+1 < k) (h : Matching G (Sq k))
    (l : G.l + Sq k * Fintype.card (Name k) ≤ n)
    (r : G.r + Sq k * Fintype.card (Name k) ≤ m) :
    ¬ Counting.WidthLE d (fun X : Counting.Table n m => evaluate G X) := by
  intro agree
  let o : Fin k := ⟨0,by omega⟩
  apply separates h o
  obtain ⟨D,c,_,hc⟩ := samples (F := ℚ) (G.deg+1) (Sq k)
  rw [filter_eq G _ D c hc,filter_eq G _ D c hc]
  refine sum_congr rfl fun W _ => congrArg (_ * ·) ?_
  refine sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  obtain ⟨a,ha⟩ := selectors ℚ G.L (Name k) k (Sq k) h.bounds.1
  obtain ⟨b,hb⟩ := selectors ℚ G.R (Name k) k (Sq k) h.bounds.2
  rw [collapse G _ a b ha hb,collapse G _ a b ha hb]
  refine sum_congr rfl fun p hp => congrArg (_ * ·) ?_
  obtain ⟨s,t⟩ := mem_product.mp hp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (size (Name k) _ l p.1 s)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (size (Name k) _ r p.2 t)
  rw [← board_eq e f,← board_eq e f]
  exact congrArg C (agree _ _ (twin o e f (unitBit o 1) W u room))

theorem alphabet_size (k : ℕ) : alphabet k = 2^k := by
  simp [alphabet,Row,Bit,ZMod.card]

/-- A quantitative obstruction for any nonzero normalization. -/
theorem counting_lower (room : d+1 < k) (h : Matching G (k^2))
    (l : G.l + k^3 * 2^k ≤ n) (r : G.r + k^3 * 2^k ≤ m)
    (a : ℚ) (ha : a ≠ 0) :
    ¬ Counting.WidthLE d (fun X : Counting.Table n m => a * evaluate G X) := by
  have s : Sq k = k^2 := by simp [Sq,Pair,pow_two]
  have eq : Sq k * Fintype.card (Name k) = k^3 * 2^k := by
    rw [s,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,alphabet_size]
    ring
  rw [← s] at h
  rw [← eq] at l r
  exact fun easy => width_obstruction room h l r
    (fun X Y p => mul_left_cancel₀ ha (easy X Y p))


end TensorFrontier.Hom.Inj
