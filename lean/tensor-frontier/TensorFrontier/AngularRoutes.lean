import TensorFrontier.AngularVertices

/-!
# Routes to a point of a link edge

Away from its own edge, distance to a moving point is the lesser
of two affine functions and the cap. This gives the triangle
inequality and rules out short detours between the two endpoints.
-/
noncomputable section
open Set Real
open scoped Classical
namespace TensorFrontier.Angles

variable {V : Type*} {G : SimpleGraph V} {x y z : Direction G}
  {u v i j : V} {s t r : ℝ}

variable [Finite V]

private theorem via_left (x : Direction G) (h : G.Adj u v) :
    δ x (node G u) ≤ δ x (node G v) + len := by
  simpa only [turn_edge h.symm] using approach x v u

theorem route (h : G.Adj u v) (a : ¬On x h) (ht : t ∈ Icc 0 len) :
    δ x (piece h t ht) =
      min π (min (δ x (node G u)+t) (δ x (node G v)+(len-t))) := by
  apply le_antisymm
  · refine le_min (δ_le _ _) (le_min ?_ ?_)
    · have p := through x (piece h t ht) u
      rwa [δ_comm (piece h t ht),δ_left] at p
    · have p := through x (piece h t ht) v
      rwa [δ_comm (piece h t ht),δ_right] at p
  rcases ht.1.eq_or_lt with rfl|p
  · rw [piece_start,add_zero]; exact (min_le_right _ _).trans (min_le_left _ _)
  rcases ht.2.eq_or_lt with rfl|q
  · rw [piece_end,sub_self,add_zero]; exact (min_le_right _ _).trans (min_le_right _ _)
  generalize e : δ x (piece h t ht) = d
  have b := best x (piece h t ht)
  rw [e] at b
  cases b with
  | cap => exact min_le_left _ _
  | @cross i j s r f g =>
    refine (min_le_right _ _).trans ?_
    rcases g.from_piece with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (min_le_left _ _).trans (add_le_add_left (f.via _) _)
    · exact (min_le_right _ _).trans (add_le_add_left (f.via _) _)
  | direct f hs hr ex ey =>
    exact (a (On.transfer ⟨p,q⟩ ⟨_,hr,ey⟩ ⟨_,hs,ex⟩)).elim

theorem piece_lip (x : Direction G) (h : G.Adj u v)
    (hs : s ∈ Icc 0 len) (ht : t ∈ Icc 0 len) :
    δ x (piece h s hs) ≤ δ x (piece h t ht) + |s-t| := by
  by_cases e : On x h
  · obtain ⟨r,hr,rfl⟩ := e
    rw [δ_piece,δ_piece,abs_sub_comm s]
    exact abs_sub_le _ _ _
  rw [route h e hs,route h e ht]
  generalize δ x (node G u) = A
  generalize δ x (node G v) = B
  rw [← min_add_add_right,← min_add_add_right]
  apply le_min
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
  refine (min_le_right _ _).trans (le_min ?_ ?_)
  · exact (min_le_left _ _).trans (by linarith only [le_abs_self (s-t)])
  · exact (min_le_right _ _).trans (by linarith only [neg_le_abs (s-t)])

theorem via_cost (x : Direction G) (p : Cost y z r) :
    δ x z ≤ δ x y + r := by
  cases p with
  | cap => exact (δ_le _ _).trans (le_add_of_nonneg_left (δ_nn _ _))
  | @cross i j s t f g =>
    have b := through x z j
    have c := approach x i j
    have e : δ x (node G i) ≤ δ x y + s := by
      rcases f.decompose with ⟨rfl,rfl⟩|⟨v,h,p,rfl⟩
      · simp
      have a := piece_lip x h (show (0:ℝ) ∈ Icc 0 len from ⟨le_rfl,len_pos.le⟩)
        (show s ∈ Icc 0 len from ⟨p.1.le,p.2.le⟩)
      rwa [piece_start,zero_sub,abs_neg,abs_of_nonneg p.1.le] at a
    linarith only [b,c,e,g.distance]
  | @direct i j h s t hs ht e f =>
    subst y z
    rw [abs_sub_comm s]
    exact piece_lip _ _ ht hs

theorem δ_triangle (x y z : Direction G) : δ x z ≤ δ x y + δ y z :=
  via_cost x (best y z)

/-- A short alternative route forces approach via one endpoint. -/
theorem detour (h : G.Adj u v) (a : ¬On x h) :
    δ x (node G u) + len = δ x (node G v) ∨
    δ x (node G v) + len = δ x (node G u) ∨
    2*π ≤ δ x (node G u) + len + δ x (node G v) := by
  have A := via_left x h
  have B := via_left x h.symm
  by_cases f : 2*π ≤ δ x (node G u) + len + δ x (node G v)
  · exact Or.inr (Or.inr f)
  obtain ⟨i,s,hs,e⟩ := reach (x := x) (u := u) (by linarith only [A,f])
  obtain ⟨j,t,ht,q⟩ := reach (x := x) (u := v) (by linarith only [B,f])
  by_cases p : i = j
  · subst j
    have r := hs.unique ht
    by_cases b : i = u
    · subst i; left; rw [e,q,turn_self,turn_edge h,r,add_zero]
    by_cases c : i = v
    · subst i; right; left; rw [e,q,turn_self,turn_edge h.symm,r,add_zero]
    linarith only [f,e,q,turn_lower G b,turn_lower G c,hs.range.1,ht.range.1,three_len]
  obtain ⟨b,hp,k,r⟩ := hs.pair ht p
  by_cases c : i = u
  · subst i
    by_cases d : j = v
    · subst j; exact (a ⟨_,_,k⟩).elim
    linarith only [e,q,f,r,turn_lower G d,(turn_range G u u).1,three_len]
  linarith only [e,q,f,r,turn_lower G c,(turn_range G j v).1,three_len]

end TensorFrontier.Angles
