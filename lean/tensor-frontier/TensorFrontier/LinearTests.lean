import TensorFrontier.Orbit
import TensorFrontier.Crossing

/-!
# Linear inequalities available under failure of selection

All tests are evaluated after an arbitrary cyclic shift. The longest
distance bound is available in the large-perimeter branch. The two
opposite-edge tests come from the absence of a pivot.
-/
namespace TensorFrontier.Polygon.Cert
open Finset

abbrev Lin := List (ℤ × Pair)
inductive Test where
  | edge (a b : ℕ)
  | tri (a b c : ℕ)
  | dia (a b : ℕ)
  | row (i : ℕ)
  | opp (i : ℕ) (right : Bool)

def block (f : ℕ → Lin) : ℕ → Lin
  | 0 => []
  | n+1 => f n ++ block f n

def band (n k : ℕ) (c : ℤ) : Lin := block (fun i => [(c,i,i+k)]) n

def terms (m : ℕ) : Test → Lin
  | .edge a b => [(1,a,b)]
  | .tri a b c => [(1,a,b),(1,a,c),(-1,b,c)]
  | .dia a b => (-11,a,b) :: band (2*m+1) 1 5
  | .row i => block (fun k => band (2*m+1) (k+1) 1) m ++
      block (fun j => [((m:ℤ)-1,i,i+(j+1))]) (2*m) ++
      band (2*m+1) 1 (-((m:ℤ)^2))
  | .opp i right => [(1,i,if right then i+m+1 else i+m),(-1,i+m,i+m+1)]

noncomputable section
variable {X : Type*} [MetricSpace X] {P : Seq X} {n m : ℕ}

def test (P : Seq X) (s : ℕ) : Lin → ℝ
  | [] => 0
  | (c,e) :: l => c*term P s e + test P s l

theorem test_append (P : Seq X) (s : ℕ) (l r : Lin) :
    test P s (l++r) = test P s l + test P s r := by
  induction l with
  | nil => simp [test]
  | cons a l ih => obtain ⟨c,e⟩ := a; simp [test,ih,add_assoc]

theorem test_block (P : Seq X) (s : ℕ) (f : ℕ → Lin) (n : ℕ) :
    test P s (block f n) = ∑ i ∈ range n, test P s (f i) := by
  induction n with
  | zero => simp [test,block]
  | succ n ih => rw [block,test_append,ih,sum_range_succ,add_comm]

theorem test_band (h : Period P n) (s k : ℕ) (c : ℤ) :
    test P s (band n k c) = c * chord P n k := by
  unfold band
  rw [test_block]
  simp only [test,term,add_zero,← mul_sum]
  congr 1
  simpa only [add_assoc,chord] using sum_rotate (n := n) (f := fun j => dist (P j) (P (j+k)))
    (fun j => by dsimp; rw [h,show j+n+k=j+k+n by omega,h]) s

theorem row_eval (h : Period P (2*m+1)) (s i : ℕ) :
    test P s (terms m (.row i)) =
    energy P (2*m+1)/2 + ((m:ℝ)-1)*row P (2*m+1) (P (s+i)) - m^2*length P (2*m+1) := by
  have e1 : (∑ j ∈ range (2*m), dist (P (s+i)) (P (s+(i+(j+1))))) =
      row P (2*m+1) (P (s+i)) := by
    rw [← h.rotation_row (s+i)]
    unfold row
    rw [sum_range_succ']
    simp only [roll,add_zero,dist_self,add_assoc]
  have e2 : (∑ k ∈ range m, chord P (2*m+1) (k+1)) = energy P (2*m+1)/2 := by
    rw [half_energy h,sum_range_succ']
    have hz : chord P (2*m+1) 0 = 0 := by simp [chord]
    rw [hz,add_zero]
  rw [terms,test_append,test_append,test_block,test_block,test_band h]
  simp only [test_band h, test, term, Int.cast_one,one_mul,add_zero,Int.cast_sub,Int.cast_natCast,
    Int.cast_neg,Int.cast_pow,← mul_sum]
  rw [e1,e2]
  change _ + _ + _ * length P (2*m+1) = _
  ring

structure Failure (P : Seq X) (m : ℕ) : Prop where
  periodic : Period P (2*m+1)
  strict : Strict P m
  fails : ¬ Selects P m
  short : ∀ i j, 11*dist (P i) (P j) ≤ 5*length P (2*m+1)

theorem Failure.test_nonneg (h : Failure P m) (s : ℕ) (t : Test) :
    0 ≤ test P s (terms m t) := by
  cases t with
  | edge a b => simp [terms,test,term]
  | tri a b c =>
    simp only [terms,test,term,Int.cast_neg,Int.cast_one]
    linarith only [dist_triangle (P (s+b)) (P (s+a)) (P (s+c)),dist_comm (P (s+a)) (P (s+b))]
  | dia a b =>
    rw [terms,test,test_band h.periodic]
    norm_num only [Int.cast_neg,Int.cast_ofNat]
    change 0 ≤ -(11:ℝ)*dist (P (s+a)) (P (s+b))+5*length P (2*m+1)
    linarith only [h.short (s+a) (s+b)]
  | row i =>
    rw [row_eval h.periodic]
    exact sub_nonneg.mpr (le_of_not_ge (fun a => h.fails ⟨s+i,a⟩))
  | opp i b =>
    obtain ⟨a,b'⟩ := lt_min_iff.mp (h.strict.opposite h.periodic (s+i))
    cases b <;> simp only [terms,test,term,Int.cast_one,Int.cast_neg,↓reduceIte,
      Bool.false_eq_true,← add_assoc] at * <;> linarith

end
end TensorFrontier.Polygon.Cert
