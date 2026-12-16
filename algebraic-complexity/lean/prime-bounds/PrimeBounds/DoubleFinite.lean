import PrimeBounds.DoubleLabels

/-! # Finite relative doubling with a marked basepoint -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]

namespace Double

set_option maxHeartbeats 900000 in
theorem finite (P : SpectralPlacementPrices K X) {S T : Finset X} {o : X}
    (ho : o ∈ T) (hTS : T ⊆ S) (hpos : 0 < P.diagonal S) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (DoubleAt P Q S T o) := by
  have : Nonempty T := ⟨⟨o,ho⟩⟩
  have : Nonempty S := ⟨⟨o,hTS ho⟩⟩
  let x : Label S T → X := loc o Subtype.val Subtype.val Subtype.val
  let y : Label S T → X := loc o Subtype.val (fun _ => o) (fun _ => o)
  let z : Label S T → X := loc o (fun _ => o) Subtype.val (fun _ => o)
  have el : P.price ((privateDiagonal K S).leftRaw T T) x = P.diagonal S := by
    rw [costLeft]
    change P.diagonal (insert o (Finset.univ.image (fun b : S => (b:X)))) = _
    rw [image_self,Finset.insert_eq_of_mem (hTS ho)]
  have ej : P.price (jointRaw K S T T) x = P.diagonal S := by
    rw [costJoint]
    change P.diagonal (insert o (Finset.univ.image (fun b : S => (b:X)) ∪
      Finset.univ.image (fun c : T => (c:X)))) = _
    rw [image_self,image_self,Finset.union_eq_left.mpr hTS,Finset.insert_eq_of_mem (hTS ho)]
  have ejy : P.price (jointRaw K S T T) y = P.diagonal S := by
    rw [costJoint]
    change P.diagonal (insert o (Finset.univ.image (fun b : S => (b:X)) ∪
      Finset.univ.image (fun _ : T => o))) = _
    rw [image_self, Finset.image_const Finset.univ_nonempty,
      Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (hTS ho)),
      Finset.insert_eq_of_mem (hTS ho)]
  have ejz : P.price (jointRaw K S T T) z = P.diagonal T := by
    rw [costJoint]
    change P.diagonal (insert o (Finset.univ.image (fun _ : S => o) ∪
      Finset.univ.image (fun c : T => (c:X)))) = _
    rw [image_self, Finset.image_const Finset.univ_nonempty,
      Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr ho),
      Finset.insert_eq_of_mem ho]
  obtain ⟨g,hg,hu,hl,hr,hj⟩ := doubling_of_placements P x y z rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (ej.trans el.symm) (hpos.trans_eq el.symm) 1 zero_le_one
  obtain ⟨Y,m,Q,p,hp⟩ := half hg
  have upp (A : Raw.{0} (Label S T) K) :
      2 * Q.price A p ≤ P.price A x + P.price A y + P.price A z := by
    rw [hp]
    simpa only [one_mul] using hu A
  have priv := @private_price K X Y _ _ _ S T _ _ P Q x y z p
    (fun r => by dsimp only; rw [hp]; simpa only [one_mul] using hl r)
    (fun r => by dsimp only; rw [hp]; simpa only [one_mul] using hr r)
  let l := @left S T
  let r := @right S T
  let f := (p ∘ l) ∘ reindex S
  let a := (p ∘ r) ∘ reindex T
  let v : Label S T := .inl (.inl ())
  have fc : f o = p v := by
    have h := wire P Q x y z p upp (l (reindex S o)) v
    rw [reindex_get S _ (hTS ho)] at h
    change 2 * dist (p (l (.inr ⟨o,hTS ho⟩))) (p v) ≤
      dist o o + dist o o + dist o o at h
    unfold f
    rw [Function.comp_apply,reindex_get S _ (hTS ho)]
    exact dist_le_zero.mp (by simp only [dist_self] at h; rw [Function.comp_apply]; linarith only [h])
  have ac : a o = p v := by
    have h := wire P Q x y z p upp (r (reindex T o)) v
    rw [reindex_get T _ ho] at h
    change 2 * dist (p (r (.inr ⟨o,ho⟩))) (p v) ≤
      dist o o + dist o o + dist o o at h
    unfold a
    rw [Function.comp_apply,reindex_get T _ ho]
    exact dist_le_zero.mp (by simp only [dist_self] at h; rw [Function.comp_apply]; linarith only [h])
  refine ⟨Y,m,Q,⟨⟨f,a,?_,?_,fc.trans ac.symm,?_,?_⟩⟩⟩
  · intro I _ A t ht
    let j := l ∘ reindex S ∘ t
    have h := priv A j (.inl (fun i => ⟨_,rfl⟩))
    have ex : x ∘ j = t := by
      funext i
      simp only [j,Function.comp_apply,reindex_get S _ (ht i)]
      rfl
    have ey : y ∘ j = t := by
      funext i
      simp only [j,Function.comp_apply,reindex_get S _ (ht i)]
      rfl
    have ez : z ∘ j = fun _ => o := by
      funext i
      simp only [j,Function.comp_apply,reindex_get S _ (ht i)]
      rfl
    rw [ex,ey,ez,P.collapsed] at h
    change Q.price A (p ∘ j) = _
    linarith only [h]
  · intro I _ A t ht
    let j := r ∘ reindex T ∘ t
    have h := priv A j (.inr (fun i => ⟨_,rfl⟩))
    have ex : x ∘ j = t := by
      funext i
      simp only [j,Function.comp_apply,reindex_get T _ (ht i)]
      rfl
    have ey : y ∘ j = fun _ => o := by
      funext i
      simp only [j,Function.comp_apply,reindex_get T _ (ht i)]
      rfl
    have ez : z ∘ j = t := by
      funext i
      simp only [j,Function.comp_apply,reindex_get T _ (ht i)]
      rfl
    rw [ex,ey,ez,P.collapsed] at h
    change Q.price A (p ∘ j) = _
    linarith only [h]
  · intro d hd
    let u : Label S T := .inr ⟨d,hd⟩
    refine ⟨p u,?_,?_,?_⟩
    · rw [fc]
      have hh := wire P Q x y z p upp u v
      change 2 * dist (p u) (p v) ≤ dist d o + dist o o + dist o o at hh
      simpa using hh
    · change 2 * dist _ (p (l (reindex S d))) ≤ _
      rw [reindex_get S d (hTS hd)]
      have hh := wire P Q x y z p upp u (l (.inr ⟨d,hTS hd⟩))
      change 2 * dist _ _ ≤ dist d d + dist o d + dist o o at hh
      simpa [dist_comm o d] using hh
    · change 2 * dist _ (p (r (reindex T d))) ≤ _
      rw [reindex_get T d hd]
      have hh := wire P Q x y z p upp u (r (.inr ⟨d,hd⟩))
      change 2 * dist _ _ ≤ dist d d + dist o o + dist o d at hh
      simpa [dist_comm o d] using hh
  · have he : 2 * Q.price (jointRaw K S T T) p = 2 * P.diagonal S + P.diagonal T := by
      rw [hp,hj]
      simp only [one_mul,ej,ejy,ejz,two_mul]
    rw [costJoint] at he
    have hv : p v ∈ S.image f ∪ T.image a :=
      Finset.mem_union_left _ (fc ▸ Finset.mem_image_of_mem f (hTS ho))
    rw [← Finset.insert_eq_of_mem hv, image_reindex, image_reindex]
    exact he

end Double
end PrimeBounds
