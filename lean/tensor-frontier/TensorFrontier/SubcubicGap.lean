import TensorFrontier.DoubleWord
import TensorFrontier.CutDensity

/-!
# A gap with thresholds per edge

For a graph with total degree d, the doubled construction with
overhead c per vertex has objective at most (2c+3)d. This is
enough to transfer a gap between two fixed fractions of the edge
count. The source constants may be real. Two interior rational
constants suffice for every target comparison.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Paired

variable {n : ℕ} {s t c a : ℝ} {u v : ℚ} {b : Bool}

def Gap (s t : ℝ) (G : Subcubic (Fin n)) (b : Bool) :=
  if b then t * G.total ≤ 2 * G.maxCut else 2 * G.maxCut ≤ s * G.total

def Input (s t : ℝ) : Problem (Symbol (Fin 3)) := fun w b =>
  ∃ (n : ℕ) (G : Subcubic (Fin n)), 0 < n ∧ w = word G ∧ Gap s t G b

theorem source_unique (st : s < t) : DisjointAnswers (Input s t) := by
  rintro w b e ⟨n,G,hn,eq,h⟩ ⟨m,H,_,ef,k⟩
  obtain ⟨rfl,p⟩ := matching (eq.symm.trans ef)
  have a := eq.symm.trans ef
  unfold word at a
  rw [p] at a
  have f := source_inj G H (matching_data a)
  subst H
  have pos : 0 < G.total := lt_of_lt_of_le hn (show n ≤ G.total by simpa using G.total_lower)
  have sep := mul_lt_mul_of_pos_right st (Nat.cast_pos (α:=ℝ) |>.mpr pos)
  cases b <;> cases e <;> simp [Gap] at h k ⊢ <;> linarith

def threshold (u v : ℚ) (c : ℝ) (n d : ℕ) (a : ℝ) :=
  ((u:ℝ)+v)*d < 2 * (a - (2*c+3)*n + d)

def error (u v : ℚ) (c : ℝ) : ℝ :=
  ((v:ℝ)-u) / (4 * (2*c+3))

theorem error_pos (uv : u < v) (hc : 0 ≤ c) : 0 < error u v c := by
  have h : (u:ℝ) < v := by exact_mod_cast uv
  exact div_pos (by linarith) (by linarith)

def amount (G : Subcubic (Fin n)) (c : ℝ) :=
  c * Fintype.card (Fin n × Bool) + G.double.maxCut

theorem identity (G : Subcubic (Fin n)) :
    amount G c = (2*c+3)*n - G.total + 2*G.maxCut := by
  simp only [amount,G.regularization,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  push_cast
  ring

theorem bounded (G : Subcubic (Fin n)) (hc : 0 ≤ c) :
    0 ≤ amount G c ∧ amount G c ≤ (2*c+3)*G.total := by
  constructor
  · exact add_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) ((Nat.cast_nonneg _).trans G.double.dense)
  have le : (n:ℝ) ≤ G.total := by
    exact_mod_cast (show n ≤ G.total by simpa using G.total_lower)
  rw [identity]
  linarith only [G.cut_le,mul_le_mul_of_nonneg_left le (show 0 ≤ 2*c+3 by linarith)]

theorem separate (G : Subcubic (Fin n)) (hn : 0 < n)
    (su : s < u) (uv : u < v) (vt : (v:ℝ) < t) (hc : 0 ≤ c) (gap : Gap s t G b)
    (ha : |a - amount G c| ≤ error u v c * amount G c) :
    threshold u v c n G.total a ↔ b = true := by
  have pos : 0 < (G.total:ℝ) := by
    exact_mod_cast lt_of_lt_of_le hn (show n ≤ G.total by simpa using G.total_lower)
  have m := mul_lt_mul_of_pos_right su pos
  have p := mul_lt_mul_of_pos_right vt pos
  have r := mul_lt_mul_of_pos_right (show (u:ℝ) < v by exact_mod_cast uv) pos
  have q : |a - amount G c| ≤ ((v:ℝ)-u)*G.total/4 := by
    refine (ha.trans (mul_le_mul_of_nonneg_left (bounded G hc).2 (error_pos uv hc).le)).trans_eq ?_
    unfold error
    have : 0 < 2*c+3 := by linarith
    field_simp
  rw [identity] at q
  obtain ⟨lo,hi⟩ := abs_le.mp q
  cases b <;> simp only [Gap,Bool.false_eq_true,↓reduceIte] at gap
  · simp only [threshold,Bool.false_eq_true,iff_false,not_lt]
    linarith only [m,r,hi,gap]
  · simp only [threshold,iff_true]
    linarith only [p,r,lo,gap]

end TensorFrontier.Cubic.Hardness.Paired
