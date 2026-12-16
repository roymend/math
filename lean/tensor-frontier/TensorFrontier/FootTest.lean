import TensorFrontier.SidePrice

/-!
# Perpendiculars at all scales

A projection of z onto an arc also projects each point from the foot
towards z. Pythagoras in the original space therefore suffices for
the limiting estimate in either direction along the base.
-/
noncomputable section
open OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks SiteTensor Set Real
open scoped Classical
namespace TensorFrontier.Sector

variable {F : Type*} [Field F] {X : Type} [MetricSpace X]

variable {x y z : X} {s a b t D : ℝ}

private theorem inside (hs : s ∈ Icc 0 D) (ha : a ∈ Icc 0 D) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*s+t*a ∈ Icc 0 D := by
  have ht' := sub_nonneg.mpr ht.2
  refine ⟨add_nonneg (mul_nonneg ht' hs.1) (mul_nonneg ht.1 ha.1),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hs.2 ht',mul_le_mul_of_nonneg_left ha.2 ht.1]

def toward (g : Arc x y) (s a t : ℝ) := g.pt ((1-t)*s+t*a)

theorem along (g : Arc x y) (hs : s ∈ Icc 0 (dist x y)) (ha : a ∈ Icc 0 (dist x y)) :
    IsSegment (toward g s a) (g.pt s) (g.pt a) := by
  refine ⟨by simp [toward],by simp [toward],?_⟩
  intro t ht v hv
  unfold toward
  rw [g.iso _ (inside hs ha ht) _ (inside hs ha hv),g.iso s hs a ha,
    show (1-t)*s+t*a-((1-v)*s+v*a) = (t-v)*(a-s) by ring,abs_mul,abs_sub_comm a]

theorem on_arc (P : SpectralPlacementPrices F X) (hX : CATZero X)
    (g : Arc x y) (hs : s ∈ Icc 0 (dist x y)) (ha : a ∈ Icc 0 (dist x y))
    (hb : b ∈ Icc 0 (dist x y))
    (ha' : 0 < |s-a|) (hb' : 0 < |s-b|) (he : |a-b| = |s-a|+|s-b|)
    (hR : 0 < dist z (g.pt s))
    (hm : ∀ v ∈ Icc 0 (dist x y), dist z (g.pt s) ≤ dist z (g.pt v))
    (hP : tri P (g.pt a) (g.pt b) z ≤ 1) :
    Wire.SideTest |s-a| |s-b| (dist z (g.pt s)) (dist z (g.pt a)) := by
  have hd := g.iso s hs a ha
  have hd' := g.iso s hs b hb
  let k := hX.segment (g.pt s) z
  rw [← hd,← hd',dist_comm z (g.pt s)]
  refine side_price P hX (along g hs ha) (along g hs hb) (hX.segment_spec (g.pt s) z)
    (by rwa [hd]) (by rwa [hd']) (by rwa [dist_comm]) ?_ ?_ hP
  · intro t ht
    unfold toward
    rw [g.iso _ (inside hs ha ht) _ (inside hs hb ht),hd,hd',
      show (1-t)*s+t*a-((1-t)*s+t*b) = t*(a-b) by ring,abs_mul,abs_of_nonneg ht.1,he]
  intro t ht
  have hm' (v) (hv : v ∈ Icc 0 (dist x y)) : dist (k t) (g.pt s) ≤ dist (k t) (g.pt v) := by
    have l : dist (g.pt s) (k t) = t*dist (g.pt s) z := hX.segment_left _ _ ht
    have r : dist (k t) z = (1-t)*dist (g.pt s) z := hX.segment_right _ _ ht
    rw [dist_comm,l]
    linarith only [dist_triangle z (k t) (g.pt v),hm v hv,r,dist_comm z (k t),dist_comm z (g.pt s)]
  have hp := g.pythagoras (k t) hs hm' (inside hs ha ht)
  rw [dist_comm (k t) (g.pt s),hX.segment_left (g.pt s) z ht,dist_comm _ (g.pt _)] at hp
  rw [hd,sq_abs]
  unfold toward
  linarith only [hp]

theorem foot (P : SpectralPlacementPrices F X) (hX : CATZero X)
    (g : Arc x y) (hs : 0 < s) (hs' : s < dist x y) (hR : 0 < dist z (g.pt s))
    (hm : ∀ v ∈ Icc 0 (dist x y), dist z (g.pt s) ≤ dist z (g.pt v))
    (hP : tri P x y z ≤ 1) (hP' : tri P y x z ≤ 1) :
    Wire.SideTest s (dist x y-s) (dist z (g.pt s)) (dist z x) ∧
    Wire.SideTest (dist x y-s) s (dist z (g.pt s)) (dist z y) := by
  have hs0 : |s-0| = s := by simp [abs_of_pos hs]
  have hs1 : |s-dist x y| = dist x y-s := by rw [abs_sub_comm,abs_of_pos (by linarith)]
  have u := on_arc P hX g ⟨hs.le,hs'.le⟩ Arc.zero_mem Arc.end_mem
    (by rwa [hs0]) (by rw [hs1];linarith)
    (by rw [hs0,hs1,zero_sub,abs_neg,abs_of_nonneg dist_nonneg];ring) hR hm
    (by rwa [g.start,g.finish])
  have v := on_arc P hX g ⟨hs.le,hs'.le⟩ Arc.end_mem Arc.zero_mem
    (by rw [hs1];linarith) (by rwa [hs0])
    (by rw [hs0,hs1,sub_zero,abs_of_nonneg dist_nonneg];ring) hR hm
    (by rwa [g.start,g.finish])
  rw [hs0,hs1,g.start] at u
  rw [hs0,hs1,g.finish] at v
  exact ⟨u,v⟩

end TensorFrontier.Sector
