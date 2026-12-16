import PrimeBounds.Sections

/-! # Relative doubling of a set of constant diagonal price

The first side is an entire ambient spectral space. The second side
agrees with it on the midpoints from the basepoint. The joint price
inequality holds against every nonempty finite set on the old side.
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]

open SpectralUltralimit

structure Relative (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y)
    (V : Set X) (B : Finset X) (o : X) where
  old : PriceEmbedding P Q
  fresh : X → Y
  iso : ∀ x ∈ V, ∀ y ∈ V, dist (fresh x) (fresh y) = dist x y
  middle : ∀ x ∈ V, ∀ y ∈ V, 2 * dist o x = dist o y → 2 * dist x y = dist o y →
    old.map x = fresh x
  margin : ∀ A : Finset X, A.Nonempty → 2 * P.diagonal A + P.diagonal B ≤
    2 * Q.diagonal (A.image old.map ∪ B.image fresh)

theorem Relative.extend {Z : Type} [MetricSpace Z] {P : SpectralPlacementPrices K X}
    {Q : SpectralPlacementPrices K Y} {R : SpectralPlacementPrices K Z}
    {V : Set X} {B : Finset X} {o : X} (D : Relative P Q V B o) (e : PriceEmbedding Q R) :
    Nonempty (Relative P R V B o) := by
  refine ⟨⟨D.old.trans e, e.map ∘ D.fresh, ?_, ?_, ?_⟩⟩
  · intro x hx y hy
    exact (e.isometry.dist_eq _ _).trans (D.iso x hx y hy)
  · intro x hx y hy h₁ h₂
    exact congrArg e.map (D.middle x hx y hy h₁ h₂)
  · intro A ha
    have h := PriceMap_diag e (A.image D.old.map ∪ B.image D.fresh)
    rw [Finset.image_union, Finset.image_image, Finset.image_image] at h
    exact (D.margin A ha).trans_eq (congrArg (2 * ·) h.symm)

namespace Double
open Sections

set_option maxHeartbeats 700000 in
theorem directed {P : SpectralPlacementPrices K X} {V : Set X} {B : Finset X} {o : X}
    (hB : B.Nonempty) {L : Type} (U : Ultrafilter L) {Z : L → Type}
    [∀ i, MetricSpace (Z i)] (H : ∀ i, SpectralPlacementPrices K (Z i))
    {S T : L → Finset X} (D : ∀ i, DoubleAt P (H i) (S i) (T i) o)
    (ho : ∀ i, o ∈ T i) (hTS : ∀ i, T i ⊆ S i) (hBT : ∀ i, B ⊆ T i)
    (hprice : ∀ i, P.diagonal B = P.diagonal (T i))
    (hS : ∀ x, ∀ᶠ i in (U : Filter L), x ∈ S i)
    (hT : ∀ x ∈ V, ∀ᶠ i in (U : Filter L), x ∈ T i) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (Relative P Q V B o) := by
  let b i := (D i).old o
  let Q := prices U H b
  have ho' : ∀ i, o ∈ S i := fun i => hTS i (ho i)
  let a := restrict (b := b) S (fun i => (D i).old) P H (fun i => (D i).left) o ho' (fun _ => rfl)
  let c := restrict (b := b) T (fun i => (D i).fresh) P H (fun i => (D i).right)
    o ho (fun i => (D i).center.symm)
  have aeq {x i} (hx : x ∈ S i) : (a x).val i = (D i).old x :=
    ite_eq_left hx
  have ceq {x i} (hx : x ∈ T i) : (c x).val i = (D i).fresh x :=
    ite_eq_left hx
  have hp {I : Type} [Fintype I] (W : Raw.{0} I K) (p : I → X) :
      Q.price W ((point U ∘ a) ∘ p) = P.price W p :=
    tendsto_private U (f := fun i => (D i).old) (fun i => (D i).left)
      ho' (fun _ => rfl) W p (fun j => hS (p j))
  have iso : Isometry (point U ∘ a) := by
    apply Isometry.of_dist_eq
    intro x y
    have h := hp (Raw.diagonal (Fin 2) K (Fin 2)) ![x,y]
    rw [Q.wire,P.wire] at h
    exact h
  let e : PriceEmbedding P Q := ⟨_, iso, hp⟩
  refine ⟨_,_,Q,⟨⟨e,point U ∘ c,?_,?_,?_⟩⟩⟩
  · intro x hx y hy
    apply tendsto_nhds_unique (tendsto_dist U (c x) (c y))
    apply tendsto_const_nhds.congr'
    filter_upwards [hT x hx,hT y hy] with i ix iy
    rw [ceq ix,ceq iy,Keeps.dist_eq (D i).right ix iy]
  · intro x hx y hy h₁ h₂
    apply dist_eq_zero.mp
    apply tendsto_nhds_unique (tendsto_dist U (a x) (c x))
    apply tendsto_const_nhds.congr'
    filter_upwards [hT x hx,hT y hy] with i ix iy
    rw [aeq (hTS i ix),ceq ix,(D i).midpoint (ho i) (hTS i) ix iy h₁ h₂,dist_self]
  · intro A ha
    have hlim := (tendsto_union U H a c A B ha).const_mul 2
    apply ge_of_tendsto hlim
    filter_upwards [A.eventually_all.mpr (fun x _ => hS x)] with i hi
    have ea : A.image (fun x => (a x).val i) = A.image (D i).old :=
      Finset.image_congr (fun _ hx => aeq (hi _ hx))
    have ec : B.image (fun x => (c x).val i) = B.image (D i).fresh :=
      Finset.image_congr (fun _ hx => ceq (hBT i hx))
    simp only [ea,ec]
    exact (D i).growth (fun _ hx => hi _ hx) ha (hBT i) hB (hprice i)

end Double

/-- Duplicate a region whose finite subsets add no cost to its boundary. -/
theorem relative_double (P : SpectralPlacementPrices K X) {V : Set X} {B : Finset X} {o : X}
    (ho : o ∈ V) (hb : B.Nonempty) (hB : (B : Set X) ⊆ V) (hpos : 0 < P.diagonal B)
    (hull : ∀ T : Finset X, B ⊆ T → (T : Set X) ⊆ V → P.diagonal B = P.diagonal T) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      CATZero Y ∧ Nonempty (Relative P Q V B o) := by
  let S (u : Finset X) := insert o (B ∪ u)
  let T (u : Finset X) := (S u).filter (· ∈ V)
  have ho' : ∀ u, o ∈ T u :=
    fun u => Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,ho⟩
  have hTS : ∀ u, T u ⊆ S u := fun _ => Finset.filter_subset _ _
  have hBT : ∀ u, B ⊆ T u := fun _ _ hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hx),hB hx⟩
  choose Y m Q hd using fun u => Double.finite P (ho' u) (hTS u)
    (hpos.trans_le (P.diagonal_mono ((hBT u).trans (hTS u))))
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  have hS (x : X) : ∀ᶠ u in (U : Filter (Finset X)), x ∈ S u := by
    apply (eventually_ge_atTop ({x} : Finset X)).filter_mono (Ultrafilter.of_le _) |>.mono
    intro u hu
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.singleton_subset_iff.mp hu))
  have hT (x) (hx : x ∈ V) : ∀ᶠ u in (U : Filter (Finset X)), x ∈ T u :=
    (hS x).mono fun _ h => Finset.mem_filter.mpr ⟨h,hx⟩
  obtain ⟨Z,mZ,R,⟨e⟩⟩ := Double.directed hb U Q (S := S) (T := T) (o := o)
    (P := P) (fun u => (hd u).some) ho' hTS hBT
    (fun u => hull _ (hBT u) (fun _ h => (Finset.mem_filter.mp h).2)) hS hT
  obtain ⟨W,mW,D,⟨j⟩,_,hW⟩ := R.exists_complete_catZero_extension
  exact ⟨W,mW,D,hW,e.extend j⟩

end PrimeBounds
