import TensorFrontier.Pivot

/-!
# Cyclic indexing and the no-pivot test

Indices here are naturals with a periodicity law. This makes all arcs
ordinary intervals of integers. A value may occur at multiple labels.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {P : Seq X} {n m : ℕ}

def roll (P : Seq X) (s : ℕ) : Seq X := fun i => P (s+i)

def Period (P : Seq X) (n : ℕ) : Prop := ∀ i, P (i+n) = P i

def Selects (P : Seq X) (m : ℕ) : Prop := ∃ i : ℕ, Works P m (P i)

def Strict (P : Seq X) (m : ℕ) : Prop :=
  ∀ s t : ℕ, t ≤ m+1 →
    min (dist (P s) (P (s+t))) (dist (P (s+(m+1))) (P (s+t))) <
    dist (P s) (P (s+(m+1)))

omit [MetricSpace X] in
theorem roll_roll (P : Seq X) (s t : ℕ) : roll (roll P s) t = roll P (s+t) := by
  funext i; simp [roll,add_assoc]

omit [MetricSpace X] in
theorem sum_rotate {f : ℕ → ℝ} (h : Period f n) (s : ℕ) :
    (∑ i ∈ range n, f (s+i)) = ∑ i ∈ range n, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e := sum_range_succ (fun i => f (s+i)) n
    rw [sum_range_succ',h s,ih,add_zero] at e
    refine Eq.trans ?_ (add_right_cancel e)
    exact sum_congr rfl fun i _ => by rw [show s+1+i=s+(i+1) by omega]

namespace Period
omit [MetricSpace X] in
theorem reduce (h : Period P n) (i : ℕ) : P (i%n) = P i := by
  by_cases hn : n = 0
  · simp [hn]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i n with a|a
    · rw [Nat.mod_eq_of_lt a]
    rw [Nat.mod_eq_sub_mod a, ih _ (by omega), ← h (i-n), Nat.sub_add_cancel a]

omit [MetricSpace X] in
theorem rotate (h : Period P n) (s : ℕ) : Period (roll P s) n :=
  fun i => by simp only [roll,← add_assoc, h _]

omit [MetricSpace X] in
theorem rotation_sum (h : Period P n) (s : ℕ) (f : X → ℝ) :
    (∑ i ∈ range n, f (roll P s i)) = ∑ i ∈ range n, f (P i) :=
  sum_rotate (f := fun i => f (P i)) (fun i => by dsimp; rw [h]) s

theorem rotation_row (h : Period P n) (s : ℕ) (x : X) :
    row (roll P s) n x = row P n x := h.rotation_sum s (dist x)

theorem rotation_energy (h : Period P n) (s : ℕ) :
    energy (roll P s) n = energy P n := same_energy (h.rotation_sum s)

theorem rotation_length (h : Period P n) (s : ℕ) :
    length (roll P s) n = length P n := by
  have e := sum_rotate (n := n) (f := fun i => dist (P i) (P (i+1)))
    (fun i => by dsimp; rw [h,show i+n+1=i+1+n by omega,h]) s
  simpa only [length,roll,add_assoc] using e

theorem transfer (h : Period P (2*m+1)) (s : ℕ) (a : Selects (roll P s) m) :
    Selects P m := by
  obtain ⟨i,hi⟩ := a
  unfold Works at hi
  rw [h.rotation_energy,h.rotation_length,h.rotation_row] at hi
  exact ⟨s+i,hi⟩
end Period

theorem add_length (p : Seq X) (a b : ℕ) :
    length p (a+b) = length p a + length (roll p a) b := by
  unfold length roll
  rw [sum_range_add]
  simp only [add_assoc]

theorem dist_le_chain_length (p : Seq X) (n : ℕ) :
    dist (p 0) (p n) ≤ length p n := by
  induction n with
  | zero => simp [length]
  | succ n ih =>
    rw [length_succ]
    exact (dist_triangle _ (p n) _).trans (add_le_add_left ih _)

theorem block_distance (p : Seq X) {i j : ℕ} (h : i ≤ j) :
    length p i + dist (p i) (p j) ≤ length p j := by
  have he := add_length p i (j-i)
  rw [Nat.add_sub_of_le h] at he
  rw [he]
  have b := dist_le_chain_length (roll p i) (j-i)
  simp only [roll,add_zero,Nat.add_sub_of_le h] at b
  exact add_le_add_right b _

private theorem first_pivot (hX : CAT0 X) (h : Period P (2*m+1))
    {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ m)
    (e : dist (P 0) (P (m+1)) ≤ min (dist (P 0) (P t)) (dist (P (m+1)) (P t))) :
    Selects P m := by
  let q := rev (roll P (m+1)) m
  have q0 : q 0 = P 0 := by
    simp only [q,rev,roll,Nat.sub_zero]
    rw [show m+1+m = 0+(2*m+1) by omega,h]
  have qm : q m = P (m+1) := by simp [q,rev,roll]
  have total : length P (2*m+1) = length P (m+1) + length q m := by
    unfold q
    rw [length_rev,← add_length,show 2*m+1 = m+1+m by omega]
  have part (f : X → ℝ) :
      (∑ i ∈ range (2*m+1), f (P i)) =
      (∑ i ∈ range m, f (shift P i)) + ∑ i ∈ range (m+1), f (q i) := by
    rw [← h.rotation_sum 1 f]
    unfold q
    rw [sum_rev,show 2*m+1 = m+(m+1) by omega,sum_range_add]
    congr 1
    · exact sum_congr rfl fun i _ => by simp [roll,shift,add_comm]
    · exact sum_congr rfl fun i _ => by
        simp only [roll]; rw [show 1+(m+i) = m+1+i by omega]
  rcases pivot hX ht ht' q0 qm part total (le_min_iff.mp e).1 (le_min_iff.mp e).2 with a|a
  · exact ⟨0,a⟩
  · exact ⟨m+1,a⟩

/-- Failure of selection forces every opposite diagonal to be
strictly longer than one of the two distances to each pivot candidate.
The two endpoints themselves are included. -/
theorem no_pivot (hX : CAT0 X) (h : Period P (2*m+1)) (hm : 1 ≤ m)
    (hs : ¬ Selects P m) : Strict P m := by
  intro s t ht
  have core (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ m) :
      min (dist (P s) (P (s+k))) (dist (P (s+(m+1))) (P (s+k))) <
        dist (P s) (P (s+(m+1))) := by
    by_contra! he
    apply hs
    apply h.transfer s
    apply first_pivot hX (h.rotate s) hk hk'
    simpa only [roll,add_zero] using he
  have hd : 0 < dist (P s) (P (s+(m+1))) :=
    lt_of_le_of_lt (le_min dist_nonneg dist_nonneg) (core 1 le_rfl hm)
  by_cases ht0 : t = 0
  · simpa [ht0,min_eq_left (show 0 ≤ dist (P (s+(m+1))) (P s) from dist_nonneg)] using hd
  by_cases ht1 : t = m+1
  · simpa [ht1,min_eq_right hd.le] using hd
  exact core t (by omega) (by omega)

end TensorFrontier.Polygon
