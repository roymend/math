import TensorFrontier.Chords

/-!
# Five point averaging

The proof uses one Ptolemy inequality at each vertex. No assumption
is made about a convex cyclic ordering of these five points.
-/
noncomputable section
open Finset
namespace TensorFrontier.Polygon
variable {X : Type*} [MetricSpace X] {P : Seq X} {m n : ℕ} {D : ℝ}

def Bounded (P : Seq X) (D : ℝ) : Prop := ∀ i j, dist (P i) (P j) ≤ D

set_option maxHeartbeats 700000 in
theorem pentagon (hX : CAT0 X) (x0 x1 x2 x3 x4 : X)
    (d0 : dist x0 x2 ≤ D)
    (d1 : dist x1 x3 ≤ D)
    (d2 : dist x2 x4 ≤ D)
    (d3 : dist x3 x0 ≤ D)
    (d4 : dist x4 x1 ≤ D) :
    dist x0 x2 + dist x1 x3 + dist x2 x4 + dist x3 x0 + dist x4 x1 ≤
    dist x0 x1 + dist x1 x2 + dist x2 x3 + dist x3 x4 + dist x4 x0 + 2*D := by
  let s0 := dist x0 x1
  let q0 := dist x0 x2
  let s1 := dist x1 x2
  let q1 := dist x1 x3
  let s2 := dist x2 x3
  let q2 := dist x2 x4
  let s3 := dist x3 x4
  let q3 := dist x3 x0
  let s4 := dist x4 x0
  let q4 := dist x4 x1
  have ns0 : 0 ≤ s0 := dist_nonneg
  have t0 : 0 ≤ s0+s1-q0 := sub_nonneg.mpr (dist_triangle _ _ _)
  have p0 : q0*q1 ≤ s0*s2 + q3*s1 := by
    have e := hX.ptolemy x0 x1 x2 x3
    rw [dist_comm x0 x3, dist_comm x2 x1] at e
    exact e
  change q0 ≤ D at d0
  have ns1 : 0 ≤ s1 := dist_nonneg
  have t1 : 0 ≤ s1+s2-q1 := sub_nonneg.mpr (dist_triangle _ _ _)
  have p1 : q1*q2 ≤ s1*s3 + q4*s2 := by
    have e := hX.ptolemy x1 x2 x3 x4
    rw [dist_comm x1 x4, dist_comm x3 x2] at e
    exact e
  change q1 ≤ D at d1
  have ns2 : 0 ≤ s2 := dist_nonneg
  have t2 : 0 ≤ s2+s3-q2 := sub_nonneg.mpr (dist_triangle _ _ _)
  have p2 : q2*q3 ≤ s2*s4 + q0*s3 := by
    have e := hX.ptolemy x2 x3 x4 x0
    rw [dist_comm x2 x0, dist_comm x4 x3] at e
    exact e
  change q2 ≤ D at d2
  have ns3 : 0 ≤ s3 := dist_nonneg
  have t3 : 0 ≤ s3+s4-q3 := sub_nonneg.mpr (dist_triangle _ _ _)
  have p3 : q3*q4 ≤ s3*s0 + q1*s4 := by
    have e := hX.ptolemy x3 x4 x0 x1
    rw [dist_comm x3 x1, dist_comm x0 x4] at e
    exact e
  change q3 ≤ D at d3
  have ns4 : 0 ≤ s4 := dist_nonneg
  have t4 : 0 ≤ s4+s0-q4 := sub_nonneg.mpr (dist_triangle _ _ _)
  have p4 : q4*q0 ≤ s4*s1 + q2*s0 := by
    have e := hX.ptolemy x4 x0 x1 x2
    rw [dist_comm x4 x2, dist_comm x1 x0] at e
    exact e
  change q4 ≤ D at d4
  change q0+q1+q2+q3+q4 ≤ s0+s1+s2+s3+s4+2*D
  rcases eq_or_lt_of_le (show 0 ≤ s0+s1+s2+s3+s4 by positivity) with h|h
  · have hd : 0 ≤ D := le_trans (show 0 ≤ q0 from dist_nonneg) d0
    linarith only [h,t0,t1,t2,t3,t4,hd]
  apply le_of_mul_le_mul_left _ h
  linarith only [p0,p1,p2,p3,p4,
    mul_nonneg t0 t1, mul_le_mul_of_nonneg_left d3 ns1,
    mul_nonneg t1 t2, mul_le_mul_of_nonneg_left d4 ns2,
    mul_nonneg t2 t3, mul_le_mul_of_nonneg_left d0 ns3,
    mul_nonneg t3 t4, mul_le_mul_of_nonneg_left d1 ns4,
    mul_nonneg t4 t0, mul_le_mul_of_nonneg_left d2 ns0]


private theorem pentagon_sum (hX : CAT0 X) (h : Period P n) (bd : Bounded P D)
    (a b c d e : ℕ) (hn : a+b+c+d+e = n) :
    chord P n (a+b) + chord P n (b+c) + chord P n (c+d) +
    chord P n (d+e) + chord P n (e+a) ≤
    chord P n a + chord P n b + chord P n c + chord P n d + chord P n e + 2*n*D := by
  have hp (i : ℕ) :
      dist (P i) (P (i+(a+b))) + dist (P (i+a)) (P (i+a+(b+c))) +
      dist (P (i+(a+b))) (P (i+(a+b)+(c+d))) +
      dist (P (i+(a+b+c))) (P (i+(a+b+c)+(d+e))) +
      dist (P (i+(a+b+c+d))) (P (i+(a+b+c+d)+(e+a))) ≤
      dist (P i) (P (i+a)) + dist (P (i+a)) (P (i+a+b)) +
      dist (P (i+(a+b))) (P (i+(a+b)+c)) +
      dist (P (i+(a+b+c))) (P (i+(a+b+c)+d)) +
      dist (P (i+(a+b+c+d))) (P (i+(a+b+c+d)+e)) + 2*D := by
    rw [show i+(a+b+c)+(d+e) = i+n by omega,show i+(a+b+c+d)+(e+a)=i+a+n by omega,
      show i+(a+b+c+d)+e=i+n by omega, h i,h (i+a)]
    simpa only [add_assoc] using pentagon hX (P i) (P (i+a)) (P (i+(a+b)))
      (P (i+(a+b+c))) (P (i+(a+b+c+d))) (bd _ _) (bd _ _) (bd _ _) (bd _ _) (bd _ _)
  have H := sum_le_sum (s := range n) (fun i _ => hp i)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,chord_add_start h] at H
  change chord P n (a+b) + chord P n (b+c) + chord P n (c+d) +
    chord P n (d+e) + chord P n (e+a) ≤
    chord P n a + chord P n b + chord P n c + chord P n d + chord P n e + n*(2*D) at H
  linarith only [H]

/-- Five diagonal spacings with total twice the order can be prescribed
arbitrarily, provided none exceeds half the order. -/
theorem five_gaps (hX : CAT0 X) (h : Period P (2*m+1)) (bd : Bounded P D)
    (u v w x y : ℕ) (hu : u ≤ m) (hv : v ≤ m) (hw : w ≤ m) (hx : x ≤ m) (hy : y ≤ m)
    (hs : u+v+w+x+y = 2*(2*m+1)) :
    (2*(m:ℝ)+1)*(length P (2*m+1)-2*D) ≤
      gap P (2*m+1) u + gap P (2*m+1) v + gap P (2*m+1) w +
      gap P (2*m+1) x + gap P (2*m+1) y := by
  let n := 2*m+1
  let a := n-v-x
  let b := n-w-y
  let c := n-x-u
  let d := n-y-v
  let e := n-u-w
  have he : a+b+c+d+e = 2*m+1 := by unfold a b c d e n; omega
  have H := pentagon_sum hX h bd a b c d e he
  rw [show a+b=u by unfold a b n;omega,show b+c=v by unfold b c n;omega,
      show c+d=w by unfold c d n;omega,show d+e=x by unfold d e n;omega,
      show e+a=y by unfold e a n;omega] at H
  have h1 : (a:ℝ)+b+c+d+e = 2*m+1 := by exact_mod_cast he
  have h2 : (u:ℝ)+v+w+x+y = 2*(2*m+1) := by exact_mod_cast hs
  push_cast at H
  have g := gap_nonneg h
  have ga := g a
  have gb := g b
  have gc := g c
  have gd := g d
  have ge := g e
  unfold gap at ga gb gc gd ge ⊢
  linarith only [H,ga,gb,gc,gd,ge,
    congrArg (fun z => z*length P (2*m+1)) h1,
    congrArg (fun z => z*length P (2*m+1)) h2]


end TensorFrontier.Polygon
