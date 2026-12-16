import TensorFrontier.Crossing
import TensorFrontier.Pentagon
import TensorFrontier.ThinFailure

/-!
# Selection for short perimeter relative to diameter

A and B are the ends of a diameter. The transition lemma supplies
two consecutive positions on each of the two chains. The middle
coordinate belongs to one of these chains. Take the two positions
from the other chain as U and V.
-/
noncomputable section
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {P : Seq X} {m n r : ℕ}

private theorem rel_min {u v w D : ℝ} (h : min u v < w) (hp : 0 < D) :
    min (u/D) (v/D) < w/D := by
  rw [min_lt_iff] at h ⊢
  exact h.imp (fun e => div_lt_div_of_pos_right e hp) (fun e => div_lt_div_of_pos_right e hp)

private theorem obstruction (hX : CAT0 X) (g : Chart X) (T U V : X)
    (bd : ∀ W ∈ ({T,U,V} : Set X), dist g.A W ≤ dist g.A g.B ∧ dist g.B W ≤ dist g.A g.B)
    (per : dist g.A T + dist g.B T + dist g.A U + dist U V + dist g.B V ≤ 2.2*dist g.A g.B)
    (h1 : g.x U ≤ g.x T) (h2 : g.x T ≤ g.x V)
    (hh : min (dist g.B T) (dist g.B U) < dist T U)
    (hl : min (dist g.A T) (dist g.A V) < dist T V)
    (hi : dist U V < min (dist T U) (dist T V)) : False := by
  have t := g.draw (bd T (by simp)).1 (bd T (by simp)).2
  have u := g.draw (bd U (by simp)).1 (bd U (by simp)).2
  have v := g.draw (bd V (by simp)).1 (bd V (by simp)).2
  have hs : g.d g.A T + g.d g.B T + g.d g.A U + g.d U V + g.d g.B V ≤ 2.2 := by
    unfold Chart.d
    simp only [← add_div]
    exact (div_le_iff₀ g.pos).mpr per
  have hu : g.d g.B U ≤ g.d U V + g.d g.B V := by
    rw [g.comm U V,add_comm]
    exact g.tri _ _ _
  exact Thin.impossible t u v hs (g.lower hX U V) hu (g.tri _ _ _) h1 h2
    (g.upper hX t u) (g.upper hX t v) (rel_min hh g.pos) (rel_min hl g.pos)
    (lt_min_iff.mpr ⟨div_lt_div_of_pos_right (lt_min_iff.mp hi).1 g.pos,
      div_lt_div_of_pos_right (lt_min_iff.mp hi).2 g.pos⟩)

private theorem crossing_distances (h : Period P (2*m+1)) (hs : Strict P m)
    {i : ℕ} (hi : i < r) (hr : r ≤ i+m+1) (hi' : i+m+2 ≤ 2*m+1) :
    (min (dist (P r) (P (i+1))) (dist (P r) (P (i+m+2))) < dist (P (i+1)) (P (i+m+2))) ∧
    (min (dist (P 0) (P (i+1))) (dist (P 0) (P (i+m+1))) < dist (P (i+1)) (P (i+m+1))) ∧
    dist (P (i+m+2)) (P (i+m+1)) <
      min (dist (P (i+1)) (P (i+m+2))) (dist (P (i+1)) (P (i+m+1))) ∧
    (min (dist (P r) (P (i+m+1))) (dist (P r) (P i)) < dist (P (i+m+1)) (P i)) ∧
    (min (dist (P 0) (P (i+m+1))) (dist (P 0) (P (i+1))) < dist (P (i+m+1)) (P (i+1))) ∧
    dist (P i) (P (i+1)) <
      min (dist (P (i+m+1)) (P i)) (dist (P (i+m+1)) (P (i+1))) := by
  have a := hs.around (i := i+1) (j := r) (by omega) (by omega)
  rw [show i+1+m+1=i+m+2 by omega] at a
  have b := hs.around (i := i+m+1) (j := 0+(2*m+1)) (by omega) (by omega)
  rw [show i+m+1+m+1=i+1+(2*m+1) by omega,h,h] at b
  have c := hs.opposite h (i+1)
  rw [show i+1+m=i+m+1 by omega,show i+1+(m+1)=i+m+2 by omega,dist_comm,min_comm] at c
  have d := hs.around (i := i) (j := r) (by omega) hr
  rw [dist_comm (P i) (P (i+m+1)),min_comm] at d
  have e := hs.opposite h (i+m+1)
  rw [show i+m+1+m=i+(2*m+1) by omega,show i+m+1+(m+1)=i+1+(2*m+1) by omega,h,h] at e
  refine ⟨a,?_,c,d,b,e⟩
  rwa [min_comm,dist_comm (P (i+1)) (P (i+m+1))]

private theorem perimeter1 (h : Period P n) {i : ℕ} (hi : i < r)
    (hr : r ≤ i+m+1) (hi' : i+m+2 ≤ n) :
    dist (P 0) (P (i+1)) + dist (P r) (P (i+1)) + dist (P 0) (P (i+m+2)) +
      dist (P (i+m+2)) (P (i+m+1)) + dist (P r) (P (i+m+1)) ≤ length P n := by
  have hc := block_distance P hi'
  rw [show P n = P 0 by simpa using h 0,dist_comm] at hc
  rw [dist_comm (P r) (P (i+1)),dist_comm (P (i+m+2)) (P (i+m+1))]
  linarith only [hc,dist_le_chain_length P (i+1),block_distance P (show i+1 ≤ r by omega),
    block_distance P hr,block_distance P (show i+m+1 ≤ i+m+2 by omega)]

private theorem perimeter2 (h : Period P n) {i : ℕ} (hi : i < r)
    (hr : r ≤ i+m+1) (hi' : i+m+2 ≤ n) :
    dist (P 0) (P (i+m+1)) + dist (P r) (P (i+m+1)) + dist (P 0) (P i) +
      dist (P i) (P (i+1)) + dist (P r) (P (i+1)) ≤ length P n := by
  have hc := block_distance P (show i+m+1 ≤ n by omega)
  rw [show P n = P 0 by simpa using h 0,dist_comm] at hc
  rw [dist_comm (P r) (P (i+1))]
  linarith only [hc,dist_le_chain_length P i,block_distance P (show i+1 ≤ r by omega),
    block_distance P hr,block_distance P (show i ≤ i+1 by omega)]

theorem thin (hX : CAT0 X) (h : Period P (2*m+1)) (hm : 1 ≤ m)
    (hr : 0 < r) (hr' : r < 2*m+1) (hp : 0 < dist (P 0) (P r))
    (bd : Bounded P (dist (P 0) (P r))) (hs : length P (2*m+1) ≤ 2.2*dist (P 0) (P r)) :
    Selects P m := by
  by_contra hn
  have st := no_pivot hX h hm hn
  let g : Chart X := ⟨P 0,P r,hp⟩
  let f := fun i => g.x (P i)
  have hf (i : ℕ) := g.draw (bd 0 i) (bd r i)
  have h0 : f 0 = 0 := g.xA
  have he : f (2*m+1) = 0 := by
    unfold f
    rw [show P (2*m+1) = P 0 by simpa using h 0]
    exact h0
  obtain ⟨i,hi,hr2,hi',h1,h2⟩ := crossing f hr hr' h0 he g.xB
    (fun j => (hf j).lo) (fun j => (hf j).hi)
  obtain ⟨a,b,c,d,e,w⟩ := crossing_distances h st hi hr2 hi'
  have all (i j k : ℕ) (W : X) (hw : W ∈ ({P i,P j,P k} : Set X)) :
      dist g.A W ≤ dist g.A g.B ∧ dist g.B W ≤ dist g.A g.B := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl <;> exact ⟨bd 0 _,bd r _⟩
  rcases le_total (f (i+1)) (f (i+m+1)) with ht|ht
  · exact obstruction hX g _ _ _ (all _ _ _) ((perimeter1 h hi hr2 hi').trans hs) h2 ht a b c
  · exact obstruction hX g _ _ _ (all _ _ _) ((perimeter2 h hi hr2 hi').trans hs) h1 ht d e w

end TensorFrontier.Polygon
