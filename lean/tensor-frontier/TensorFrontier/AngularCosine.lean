import TensorFrontier.AngularRoutes
import TensorFrontier.SineJoin

/-!
# Cosine support functions along an edge

For a direction outside the edge, the two rays of approach cannot
cross at an angle smaller than π unless one goes through the other.
This supplies a trigonometric upper support at every position.
-/
noncomputable section
open Set Real
open scoped Classical
namespace TensorFrontier.Angles

variable {V : Type*} {G : SimpleGraph V} {x y z : Direction G}
  {u v i j : V} {s t r : ℝ}

def facing [Finite V] (x y : Direction G) := cos (δ x y)

private theorem cos_fold {a b : ℝ} (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 (2*π))
    (h : min b (2*π-b) ≤ a) : cos a ≤ cos b := by
  rcases le_total b π with p|p
  · rw [min_eq_left (by linarith : b ≤ 2*π-b)] at h
    exact cos_le_cos_of_nonneg_of_le_pi hb.1 ha.2 h
  · rw [min_eq_right (by linarith : 2*π-b ≤ b)] at h
    rw [← cos_two_pi_sub b]
    exact cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hb.2) ha.2 h

variable [Finite V]

theorem back_support (x : Direction G) (h : G.Adj u v)
    (ht : t ∈ Icc 0 len) :
    facing x (piece h t ht) ≤ cos (δ x (node G u)-t) := by
  rw [facing,← cos_abs (δ x (node G u)-t)]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (δ_le _ _)
  apply abs_le.mpr
  have a := δ_triangle x (piece h t ht) (node G u)
  rw [δ_comm (piece h t ht),δ_left] at a
  have b := δ_triangle (node G u) x (piece h t ht)
  rw [δ_comm (node G u) x,δ_left] at b
  constructor <;> linarith

theorem front_support (h : G.Adj u v) (a : ¬On x h)
    (p : δ x (node G u) + len ≤ δ x (node G v) ∨
      2*π ≤ δ x (node G u) + len + δ x (node G v))
    (ht : t ∈ Icc 0 len) :
    facing x (piece h t ht) ≤ cos (δ x (node G u)+t) := by
  apply cos_fold ⟨δ_nn _ _,δ_le _ _⟩
  · exact ⟨add_nonneg (δ_nn _ _) ht.1,by linarith only [δ_le x (node G u),ht.2,len_lt]⟩
  rw [route h a ht]
  apply le_min
  · exact min_le_iff.mpr (by rcases le_total (δ x (node G u)+t) π with k|k
                             · exact Or.inl k
                             · exact Or.inr (by linarith))
  refine le_min (min_le_left _ _) ?_
  rcases p with p|p
  · exact (min_le_left _ _).trans (by linarith only [p,ht.2])
  · exact (min_le_right _ _).trans (by linarith only [p])

/-- Away from the edge, every position admits a support with phase
measured from one of the endpoints, or with value -1 at the cap. -/
private theorem phase_off (h : G.Adj u v) (a : ¬On x h) (ht : t ∈ Icc 0 len) :
    ∃ d : ℝ, facing x (piece h t ht) = cos (d+t) ∧
      ∀ s, ∀ hs : s ∈ Icc 0 len, facing x (piece h s hs) ≤ cos (d+s) := by
  let A := δ x (node G u)
  let B := δ x (node G v)
  have first (p : A+len ≤ B ∨ 2*π ≤ A+len+B)
      (e : δ x (piece h t ht) = A+t) : ∃ d : ℝ, facing x (piece h t ht) = cos (d+t) ∧
        ∀ s, ∀ hs : s ∈ Icc 0 len, facing x (piece h s hs) ≤ cos (d+s) :=
    ⟨A,congrArg cos e,fun _ hs => front_support h a p hs⟩
  have second (p : B+len ≤ A ∨ 2*π ≤ B+len+A)
      (e : δ x (piece h t ht) = B+(len-t)) : ∃ d : ℝ, facing x (piece h t ht) = cos (d+t) ∧
        ∀ s, ∀ hs : s ∈ Icc 0 len, facing x (piece h s hs) ≤ cos (d+s) := by
    refine ⟨-(B+len),?_,fun s hs => ?_⟩
    · rw [facing,e,show -(B+len)+t = -(B+(len-t)) by ring,cos_neg]
    rw [piece_flip,show -(B+len)+s = -(B+(len-s)) by ring,cos_neg]
    exact front_support h.symm (fun k => a k.flip) p _
  rcases (δ_le x (piece h t ht)).eq_or_lt with e|e
  · refine ⟨π-t,by simp [facing,e],fun s hs => ?_⟩
    apply cos_fold ⟨δ_nn _ _,δ_le _ _⟩
    · constructor <;> linarith only [ht.1,ht.2,hs.1,hs.2,len_lt]
    have r := piece_lip x h ht hs
    rcases le_total s t with p|p
    · rw [abs_of_nonneg (sub_nonneg.mpr p)] at r
      exact (min_le_left _ _).trans (by linarith only [r,e])
    · rw [abs_of_nonpos (sub_nonpos.mpr p)] at r
      exact (min_le_right _ _).trans (by linarith only [r,e])
  have q : δ x (piece h t ht) = min (A+t) (B+(len-t)) := by
    have k := route h a ht
    rw [k] at e
    have f : min (A+t) (B+(len-t)) < π := (min_lt_iff.mp e).resolve_left (lt_irrefl _)
    exact k.trans (min_eq_right f.le)
  have r : A+len=B ∨ B+len=A ∨ 2*π ≤ A+len+B := detour h a
  rcases r with r|r|r
  · exact first (Or.inl r.le) (q.trans (min_eq_left (by linarith only [r,ht.2])))
  · exact second (Or.inl r.le) (q.trans (min_eq_right (by linarith only [r,ht.1])))
  rcases le_total (A+t) (B+(len-t)) with k|k
  · exact first (Or.inr r) (q.trans (min_eq_left k))
  · exact second (Or.inr (by linarith)) (q.trans (min_eq_right k))

theorem phase (x : Direction G) (h : G.Adj u v) (ht : t ∈ Icc 0 len) :
    ∃ d : ℝ, facing x (piece h t ht) = cos (d+t) ∧
      ∀ s, ∀ hs : s ∈ Icc 0 len, facing x (piece h s hs) ≤ cos (d+s) := by
  by_cases a : On x h
  · obtain ⟨r,hr,rfl⟩ := a
    have k (s : ℝ) (hs : s ∈ Icc 0 len) :
        facing (piece h r hr) (piece h s hs) = cos (-r+s) := by
      rw [facing,δ_piece,cos_abs,show -r+s = -(r-s) by ring,cos_neg]
    exact ⟨-r,k _ _,fun _ hs => (k _ hs).le⟩
  exact phase_off h a ht

private theorem span_ordered (h : G.Adj u v)
    (hs : s ∈ Icc 0 len) (ht : t ∈ Icc 0 len) :
    Span facing (piece h s hs) (piece h t ht) (t-s) := by
  intro r hr
  have p : s+r ∈ Icc 0 len :=
    ⟨add_nonneg hs.1 hr.1,by linarith only [ht.2,hr.2]⟩
  refine ⟨piece h (s+r) p,fun x => ?_⟩
  obtain ⟨d,e,k⟩ := phase x h p
  have a := k s hs
  have b := k t ht
  rw [e]
  apply Joint.flip
  apply Joint.support
  · exact ⟨sub_nonneg.mpr hr.2, by linarith only [hr.1,hs.1,ht.2,len_lt]⟩
  · exact ⟨hr.1,by linarith only [hr.2,hs.1,ht.2,len_lt]⟩
  · rwa [show d+(s+r)+(t-s-r) = d+t by ring]
  · rwa [show d+(s+r)-r = d+s by ring]

theorem span_edge (h : G.Adj u v) (hs : s ∈ Icc 0 len) (ht : t ∈ Icc 0 len) :
    Span facing (piece h s hs) (piece h t ht) |s-t| := by
  rcases le_total s t with p|p
  · rw [abs_of_nonpos (sub_nonpos.mpr p),neg_sub]
    exact span_ordered h hs ht
  · rw [abs_of_nonneg (sub_nonneg.mpr p)]
    exact (span_ordered h ht hs).flip

theorem span_from (h : G.Adj u v) (ht : t ∈ Icc 0 len) :
    Span facing (node G u) (piece h t ht) t := by
  have e := span_edge h (show (0:ℝ) ∈ Icc 0 len from ⟨le_rfl,len_pos.le⟩) ht
  rwa [piece_start,zero_sub,abs_neg,abs_of_nonneg ht.1] at e

theorem span_pair (h : G.Adj u v) :
    Span facing (node G u) (node G v) len := by
  have e := span_from h (show len ∈ Icc 0 len from ⟨len_pos.le,le_rfl⟩)
  rwa [piece_end] at e

end TensorFrontier.Angles
