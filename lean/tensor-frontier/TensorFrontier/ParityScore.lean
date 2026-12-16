import TensorFrontier.ParityTable

/-!
# Exact maximum of the local test with prescribed inputs

All arguments to this file are in coordinates with alternating signs removed.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

abbrev Rows := Four → Six → Bool
abbrev Cols := Four → Four → Bool

def hexagon (v : Six → Bool) (b : Bool) : ℝ :=
  8 - (bit (v 0) (v 1) + bit (v 1) (v 2) + bit (v 2) (v 3) +
    bit (v 3) (v 4) + bit (v 4) (v 5) + bit (v 5) (v 0) +
    bit (v 0) b + bit (v 3) b)

def square (w : Four → Bool) : ℝ :=
  4 - (bit (w 0) (w 1) + bit (w 1) (w 2) + bit (w 2) (w 3) + bit (w 3) (w 0))

def test (v : Rows) (w : Cols) (i j : Four) :=
  bit (phase (v i (row i j)) (sign (row i j))) (phase (w j (col j i)) (sign (col j i)))

def tally (x : Bits) (v : Rows) (w : Cols) :=
  (∑ i, hexagon (v i) (x i)) + (∑ j, square (w j)) + ∑ i, ∑ j, test v w i j

def monoRow (x : Bits) : Rows := fun i _ => x i
def monoCol (y : Bits) : Cols := fun j _ => y j

theorem test_constant (x y : Bits) :
    (∑ i, ∑ j, test (monoRow x) (monoCol y) i j) = (hits x y : ℝ) := by
  simp only [hits,Nat.cast_sum,mis_eq,test,monoRow,monoCol]

theorem attain (x : Bits) : ∃ y, tally x (monoRow x) (monoCol y) = 48 + reward x := by
  obtain ⟨y,h⟩ := (value x).2
  refine ⟨y,?_⟩
  rw [tally,test_constant,h,quota_eq]
  norm_num [monoRow,monoCol,hexagon,square,bit,Four]

theorem row_round (v : Six → Bool) (i : Four) (b : Bool) :
    ∃ a : Bool, hexagon v b + (∑ j, bit (v (row i j)) a) + 2*bit a b ≤ 8 := by
  obtain ⟨a,h⟩ := six_round (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) b
  refine ⟨a,?_⟩
  rw [row_order i (fun k => bit (v k) a)]
  unfold hexagon
  linarith only [h]

theorem col_round (w : Four → Bool) (j : Four) :
    ∃ a : Bool, square w + (∑ i, bit (w (col j i)) a) ≤ 4 := by
  obtain ⟨a,h⟩ := four_round (w 0) (w 1) (w 2) (w 3)
  refine ⟨a,?_⟩
  rw [col_order j (fun k => bit (w k) a)]
  unfold square
  linarith only [h]

theorem test_change (v : Rows) (w : Cols) (z y : Bits) (i j : Four) :
    test v w i j ≤ test (monoRow z) (monoCol y) i j +
      bit (v i (row i j)) (z i) + bit (w j (col j i)) (y j) := by
  let a := phase (v i (row i j)) (sign (row i j))
  let b := phase (w j (col j i)) (sign (col j i))
  let p := phase (z i) (sign (row i j))
  let q := phase (y j) (sign (col j i))
  have first := bit_path a p b
  have last := bit_path p q b
  rw [swap_bit q b] at last
  have ap : bit a p = bit (v i (row i j)) (z i) := phase_bit _ _ _
  have bq : bit b q = bit (w j (col j i)) (y j) := phase_bit _ _ _
  change bit a b ≤ bit p q + _ + _
  linarith only [first,last,ap,bq]

theorem upper (x : Bits) (v : Rows) (w : Cols) : tally x v w ≤ 48 + reward x := by
  choose z hz using fun i => row_round (v i) i (x i)
  choose y hy using fun j => col_round (w j) j
  have row_cost := sum_le_sum (s := univ) (fun i _ => hz i)
  have col_cost := sum_le_sum (s := univ) (fun j _ => hy j)
  have compare := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => test_change v w z y i j))
  simp only [sum_add_distrib, test_constant] at row_cost col_cost compare
  rw [sum_comm (f := fun j i => bit (w j (col j i)) (y j))] at col_cost
  have lim : (hits z y : ℝ) ≤ reward z :=
    ((Nat.cast_le (α := ℝ)).mpr ((value z).1 y)).trans_eq (quota_eq z)
  norm_num only [sum_const,card_univ,Fintype.card_fin,Four,nsmul_eq_mul,Nat.cast_ofNat]
    at row_cost col_cost
  unfold tally
  linarith only [row_cost,col_cost,compare,lim,changed z x]

end TensorFrontier.Cubic.Parity
