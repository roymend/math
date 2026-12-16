import TensorFrontier.LinearTests
import TensorFrontier.Digits

/-!
# Soundness of the finite certificate language

The only quadratic primitives are Ptolemy, the midpoint case of CN
quadrilateral comparison and products of two available linear tests.
Padding consists of nonnegative multiples of orbit values. One copy
of the sum of the squared sides is always required separately.
-/
namespace TensorFrontier.Polygon.Cert
open Finset Digits

def line (n : ℕ) (c : ℤ) (e : Pair) : Lin → Poly
  | [] => []
  | (d,f) :: l => (c*d,key n e f) :: line n c e l

def times (n : ℕ) (c : ℤ) (l : Lin) : Lin → Poly
  | [] => []
  | (d,f) :: r => line n (c*d) f l ++ times n c l r

inductive Rule where
  | product (l r : Test)
  | ptolemy (a b c d : ℕ)
  | midpoint (a b c d : ℕ)

def expand (m : ℕ) (w : ℕ) : Rule → Poly
  | .product l r => times (2*m+1) w (terms m l) (terms m r)
  | .ptolemy a b c d =>
    let n := 2*m+1
    [(w,key n (a,b) (c,d)),(w,key n (a,d) (c,b)),(-(w:ℤ),key n (a,c) (b,d))]
  | .midpoint a b c d =>
    let t (i j : ℕ) := key (2*m+1) (i,j) (i,j)
    [(w,t a b),(w,t c b),(w,t a d),(w,t c d),(-(w:ℤ),t a c),(-(w:ℤ),t b d)]

abbrev Script := List (ℕ × Rule)
abbrev Padding := List (ℕ × ℕ)

def run (m : ℕ) : Script → Poly
  | [] => []
  | (w,r) :: l => expand m w r ++ run m l

def pad : Padding → Poly
  | [] => []
  | (w,i) :: l => ((w:ℤ),i) :: pad l

def result (m : ℕ) (l : Script) (a : Padding) : Poly :=
  (1,key (2*m+1) (0,1) (0,1)) :: (run m l ++ pad a)

noncomputable section
variable {X : Type*} [MetricSpace X] {P : Seq X} {n m : ℕ}

theorem eval_line (h : Period P n) (hn : 0 < n) (c : ℤ) (e : Pair) (l : Lin) :
    eval (value P n) (line n c e l) =
      ∑ s ∈ range n, (c:ℝ)*term P s e*test P s l := by
  induction l with
  | nil => simp [eval,line,test]
  | cons a l ih =>
    obtain ⟨d,f⟩ := a
    rw [line,eval,ih,key_ok h hn,Int.cast_mul]
    unfold orbit
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [test]
    ring

theorem eval_times (h : Period P n) (hn : 0 < n) (c : ℤ) (l r : Lin) :
    eval (value P n) (times n c l r) =
      ∑ s ∈ range n, (c:ℝ)*test P s r*test P s l := by
  induction r with
  | nil => simp [eval,times,test]
  | cons a r ih =>
    obtain ⟨d,f⟩ := a
    rw [times,eval_append,ih,eval_line h hn,Int.cast_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [test]
    ring

private theorem eval_ptolemy (hX : CAT0 X) (h : Period P n) (hn : 0 < n)
    (w a b c d : ℕ) :
    0 ≤ eval (value P n)
      [(w,key n (a,b) (c,d)),(w,key n (a,d) (c,b)),(-(w:ℤ),key n (a,c) (b,d))] := by
  simp only [eval,key_ok h hn,Int.cast_neg,Int.cast_natCast,add_zero,orbit,mul_sum,
    ← sum_add_distrib]
  refine sum_nonneg fun s _ => ?_
  unfold term
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left
    (hX.ptolemy (P (s+a)) (P (s+b)) (P (s+c)) (P (s+d))) (Nat.cast_nonneg (α := ℝ) w)]

private theorem eval_midpoint (hX : CAT0 X) (h : Period P n) (hn : 0 < n)
    (w a b c d : ℕ) :
    let t (i j : ℕ) := key n (i,j) (i,j)
    0 ≤ eval (value P n)
      [(w,t a b),(w,t c b),(w,t a d),(w,t c d),(-(w:ℤ),t a c),(-(w:ℤ),t b d)] := by
  dsimp only
  simp only [eval,key_ok h hn,Int.cast_neg,Int.cast_natCast,add_zero,orbit,mul_sum,
    ← sum_add_distrib]
  refine sum_nonneg fun s _ => ?_
  unfold term
  dsimp only
  have q := hX.quad (P (s+a)) (P (s+b)) (P (s+c)) (P (s+d)) (s := 1/2) (t := 1/2)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
  linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) w)]

theorem Failure.expand_nonneg (h : Failure P m) (hX : CAT0 X) (w : ℕ) (r : Rule) :
    0 ≤ eval (value P (2*m+1)) (expand m w r) := by
  cases r with
  | product l r =>
    rw [expand,eval_times h.periodic (by omega)]
    exact sum_nonneg fun s _ => mul_nonneg (mul_nonneg (by positivity)
      (h.test_nonneg s r)) (h.test_nonneg s l)
  | ptolemy a b c d => exact eval_ptolemy hX h.periodic (by omega) w a b c d
  | midpoint a b c d => exact eval_midpoint hX h.periodic (by omega) w a b c d

theorem Failure.run_nonneg (h : Failure P m) (hX : CAT0 X) (l : Script) :
    0 ≤ eval (value P (2*m+1)) (run m l) := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨w,r⟩ := a
    rw [run,eval_append]
    exact add_nonneg (h.expand_nonneg hX w r) ih

theorem pad_nonneg (P : Seq X) (n : ℕ) (a : Padding) : 0 ≤ eval (value P n) (pad a) := by
  induction a with
  | nil => exact le_rfl
  | cons z a ih =>
    obtain ⟨w,i⟩ := z
    rw [pad,eval]
    exact add_nonneg (mul_nonneg (by positivity) (value_nonneg _ _ _)) ih

private theorem Failure.strictly_positive (h : Failure P m) :
    0 < orbit P (2*m+1) (0,1) (0,1) := by
  have hd : 0 < length P (2*m+1) := by
    have hh := h.strict 0 0 (by omega)
    have h1 := (le_min dist_nonneg dist_nonneg).trans_lt hh
    linarith only [h1,h.short 0 (0+(m+1))]
  unfold orbit term
  simp only [add_zero]
  have a (i : ℕ) (_ : i ∈ range (2*m+1)) :
      0 ≤ dist (P i) (P (i+1))*dist (P i) (P (i+1)) := mul_nonneg dist_nonneg dist_nonneg
  apply sum_pos' a
  by_contra! hn
  have b : length P (2*m+1) ≤ 0 := by
    unfold length
    exact sum_nonpos fun i hi => by nlinarith [hn i hi]
  exact hd.not_ge b

def Valid (m : ℕ) (l : Script) (a : Padding) : Prop :=
  weight (result m l a) < 2^64 ∧ pack (2^64) (result m l a) = 0

instance (m : ℕ) (l : Script) (a : Padding) : Decidable (Valid m l a) := by
  unfold Valid; infer_instance

theorem certified (hX : CAT0 X) (h : Failure P m) {l : Script} {a : Padding}
    (cert : Valid m l a) : False := by
  have he := Digits.sound cert.1 cert.2 (value P (2*m+1))
  rw [result,eval,eval_append,key_ok h.periodic (by omega), Int.cast_one,one_mul] at he
  exact (add_pos_of_pos_of_nonneg h.strictly_positive
    (add_nonneg (h.run_nonneg hX l) (pad_nonneg P (2*m+1) a))).ne' he

end
end TensorFrontier.Polygon.Cert
