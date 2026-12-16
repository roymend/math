import TensorFrontier.Chords

/-!
# Cyclic symmetry for quadratic certificates

A product of two distances has four endpoint indices. Sum over all
cyclic shifts of these indices. The resulting quantity is unchanged
under a common rotation, interchanging the two factors and reversing
either edge. We give an explicit code and prove its semantics.
-/
namespace TensorFrontier.Polygon.Cert
open Finset

abbrev Pair := ℕ × ℕ

def offset (n a b : ℕ) := (n-a%n+b)%n
def encode (n a b c : ℕ) := n*(n*a+b)+c
def raw (n a b c d : ℕ) :=
  encode n (offset n a b) (min (offset n a c) (offset n a d)) (max (offset n a c) (offset n a d))

def key (n : ℕ) (e f : Pair) :=
  min (min (raw n e.1 e.2 f.1 f.2) (raw n e.2 e.1 f.1 f.2))
    (min (raw n f.1 f.2 e.1 e.2) (raw n f.2 f.1 e.1 e.2))

noncomputable section
variable {X : Type*} [MetricSpace X] {P : Seq X} {n : ℕ}

def term (P : Seq X) (s : ℕ) (e : Pair) := dist (P (s+e.1)) (P (s+e.2))

def orbit (P : Seq X) (n : ℕ) (e f : Pair) :=
  ∑ s ∈ range n, term P s e * term P s f

def value (P : Seq X) (n j : ℕ) :=
  orbit P n (0,j/n/n) (j/n%n,j%n)

theorem value_nonneg (P : Seq X) (n j : ℕ) : 0 ≤ value P n j := by
  unfold value orbit term
  exact sum_nonneg fun _ _ => mul_nonneg dist_nonneg dist_nonneg

private theorem encode_ok (P : Seq X) (hn : 0 < n) (a : ℕ) {b c : ℕ} (hb : b < n) (hc : c < n) :
    value P n (encode n a b c) = orbit P n (0,a) (b,c) := by
  simp only [value,encode,Nat.mul_add_div hn,Nat.mul_add_mod,Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc,Nat.div_eq_of_lt hc,Nat.div_eq_of_lt hb,add_zero]

omit [MetricSpace X] in
private theorem periodic (h : Period P n) (a b s : ℕ) :
    P (s+offset n a b) = P (n-a%n+s+b) := by
  have hr := (h.rotate s).reduce (n-a%n+b)
  unfold roll at hr
  unfold offset
  rw [hr,show s+(n-a%n+b)=n-a%n+s+b by omega]

private theorem raw_ok (h : Period P n) (hn : 0 < n) (a b c d : ℕ) :
    value P n (raw n a b c d) = orbit P n (a,b) (c,d) := by
  have hh : Period (fun s => term P s (a,b)*term P s (c,d)) n := by
    intro s
    have e (k : ℕ) : P (s+n+k) = P (s+k) := by rw [show s+n+k=s+k+n by omega,h]
    simp only [term,e]
  have ox (k : ℕ) : offset n a k < n := Nat.mod_lt _ hn
  unfold raw
  rw [encode_ok P hn _ (lt_of_le_of_lt (min_le_left _ _) (ox c))
    (max_lt_iff.mpr ⟨ox c,ox d⟩)]
  have H := sum_rotate hh (n-a%n)
  unfold orbit
  rw [← H]
  refine sum_congr rfl fun s _ => ?_
  have ha : P (n-a%n+s+a) = P s := by
    calc
      _ = P (n-a%n+s+a%n) := ((h.rotate (n-a%n+s)).reduce a).symm
      _ = _ := by rw [show n-a%n+s+a%n=s+n by have := Nat.mod_lt a hn; omega,h]
  rcases le_total (offset n a c) (offset n a d) with l|l
  · simp only [term,min_eq_left l,max_eq_right l,add_zero,ha,periodic h]
  · simp only [term,min_eq_right l,max_eq_left l,add_zero,ha,periodic h]
    rw [dist_comm (P (n-a%n+s+d)) (P (n-a%n+s+c))]

private theorem choose_min {f : ℕ → ℝ} {a b : ℕ} {r : ℝ} (ha : f a = r) (hb : f b = r) :
    f (min a b) = r := by
  rcases le_total a b with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem key_ok (h : Period P n) (hn : 0 < n) (e f : Pair) :
    value P n (key n e f) = orbit P n e f := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  apply choose_min <;> apply choose_min <;> rw [raw_ok h hn]
  · unfold orbit
    exact sum_congr rfl fun _ _ => congrArg (· * _) (dist_comm _ _)
  · unfold orbit
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · unfold orbit
    refine sum_congr rfl fun s _ => ?_
    simp only [term]
    rw [dist_comm (P (s+d)) (P (s+c)),mul_comm]

end
end TensorFrontier.Polygon.Cert
