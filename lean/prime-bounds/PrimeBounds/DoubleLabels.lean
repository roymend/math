import PrimeBounds.Doubling

/-! # The two old copies and their common midpoints -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]

namespace Double
variable {B C : Type} [Fintype B] [Fintype C]

private theorem unit_ex (p : Unit → Prop) : (∃ u, p u) ↔ p () :=
  ⟨fun ⟨⟨⟩,h⟩ => h, fun h => ⟨(),h⟩⟩

def loc (o : X) (l : B → X) (r u : C → X) : Label B C → X :=
  Sum.elim (Sum.elim (fun _ => o) (Sum.elim l r)) u

theorem costLeft (P : SpectralPlacementPrices K X) (p : Label B C → X) :
    P.price ((privateDiagonal K B).leftRaw C C) p =
     P.diagonal (insert (p (.inl (.inl ()))) (Finset.univ.image (fun b : B =>
        p (.inl (.inr (.inl b)))))) := by
  rw [congrPrice P left_class.symm, ← P.group, P.price_binaryDiagonal_eq]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Sum.exists, unit_ex, Function.comp_apply, left, eq_comm]

theorem costJoint (P : SpectralPlacementPrices K X) (p : Label B C → X) :
    P.price (jointRaw K B C C) p =
      P.diagonal (insert (p (.inl (.inl ()))) ((Finset.univ.image (fun b : B =>
        p (.inl (.inr (.inl b))))) ∪ (Finset.univ.image (fun c : C =>
        p (.inl (.inr (.inr c))))))) := by
  rw [congrPrice P joint_class.symm, ← P.group, P.price_binaryDiagonal_eq]
  congr 1
  ext x
  simp only [BookSite, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_union, Sum.exists, unit_ex, Function.comp_apply, eq_comm]

/-- A private or common wire is bounded by half the total cost on the three charts. -/
theorem wire (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y)
    (x y z : Label B C → X) (p : Label B C → Y)
    (h : ∀ T : Raw.{0} (Label B C) K, 2 * Q.price T p ≤
        P.price T x + P.price T y + P.price T z) (u v : Label B C) :
    2 * dist (p u) (p v) ≤ dist (x u) (x v) + dist (y u) (y v) + dist (z u) (z v) := by
  have hh := h ((Raw.diagonal (Fin 2) K (Fin 2)).group ![u,v])
  rw [← Q.group, ← P.group, ← P.group, ← P.group, Q.wire, P.wire, P.wire, P.wire] at hh
  exact hh

end Double

/-- Restricting the points of a tensor to a finite set. -/
def Keeps (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y)
    (S : Finset X) (f : X → Y) : Prop :=
  ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → X), (∀ i, p i ∈ S) →
    Q.price T (f ∘ p) = P.price T p

theorem Keeps.dist_eq {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
    {S : Finset X} {f : X → Y} (h : Keeps P Q S f) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (f x) (f y) = dist x y := by
  have he := h (Raw.diagonal (Fin 2) K (Fin 2)) ![x,y] (by
    intro i; fin_cases i
    · exact hx
    · exact hy)
  rw [P.wire, Q.wire] at he
  exact he

theorem image_val {A D : Type} (S : Finset A) (f : A → D) :
    (Finset.univ.image (fun a : S => f a)) = S.image f := by
  ext x
  simp [Subtype.exists]

theorem image_self {A : Type} (S : Finset A) :
    (Finset.univ.image (fun a : S => (a:A))) = S := by
  simp

theorem Keeps.diag {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
    {S : Finset X} {f : X → Y} (h : Keeps P Q S f) (T : Finset X) (ht : T ⊆ S) :
    Q.diagonal (T.image f) = P.diagonal T := by
  rcases T.eq_empty_or_nonempty with he|hne
  · simp [he]
  have : Nonempty T := hne.to_subtype
  have he := h (Raw.diagonal T K (Fin 2)) Subtype.val (fun i => ht i.property)
  rw [P.price_binaryDiagonal_eq, Q.price_binaryDiagonal_eq, image_self] at he
  simpa only [Function.comp_def, image_val] using he

structure DoubleAt (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y)
    (S T : Finset X) (o : X) where
  old : X → Y
  fresh : X → Y
  left : Keeps P Q S old
  right : Keeps P Q T fresh
  center : old o = fresh o
  middle : ∀ v ∈ T, ∃ m : Y, 2 * dist m (old o) ≤ dist v o ∧
      2 * dist m (old v) ≤ dist v o ∧ 2 * dist m (fresh v) ≤ dist v o
  joint : 2 * Q.diagonal (S.image old ∪ T.image fresh) = 2 * P.diagonal S + P.diagonal T

namespace Double

def reindex (S : Finset X) (x : X) : Unit ⊕ S :=
  if h : x ∈ S then .inr ⟨x,h⟩ else .inl ()

omit [MetricSpace X] in
theorem reindex_get (S : Finset X) (x : X) (h : x ∈ S) :
    reindex S x = .inr ⟨x,h⟩ := dite_eq_left h

omit [MetricSpace X] [MetricSpace Y] in
theorem image_reindex (S : Finset X) (p : Unit ⊕ S → Y) :
    S.image (p ∘ reindex S) = Finset.univ.image (fun s : S => p (.inr s)) := by
  rw [← image_val]
  exact Finset.image_congr (fun s _ => by rw [Function.comp_apply, reindex_get S s s.property])

end Double
end PrimeBounds
