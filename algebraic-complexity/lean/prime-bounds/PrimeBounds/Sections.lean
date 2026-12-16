import PrimeBounds.DoubleGrowth
import OAI.LinearAlgebra.SpectralBooks.SpectralUltralimit.GeodesicExtensionFilter

/-! # Limit maps for relative doubling -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction Filter Set
open scoped Classical Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor SiteTensor.BookFactors PermutationStretch
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]

open SpectralUltralimit

theorem PriceMap_diag {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
    (e : PriceEmbedding P Q) (S : Finset X) :
    Q.diagonal (S.image e.map) = P.diagonal S := by
  have keep : Keeps P Q S e.map := fun T p _ => e.price T p
  exact Keeps.diag keep S (Finset.Subset.refl _)

theorem diag_union (P : SpectralPlacementPrices K X) {A B : Type}
    (S : Finset A) (T : Finset B) (h : S.Nonempty) (f : A → X) (g : B → X) :
    P.price (Raw.diagonal (↥S ⊕ ↥T) K (Fin 2))
      (Sum.elim (fun x : S => f x) (fun y : T => g y)) =
        P.diagonal (S.image f ∪ T.image g) := by
  have : Nonempty S := h.to_subtype
  rw [P.price_binaryDiagonal_eq]
  congr 1
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Sum.exists,
    Sum.elim_inl,Sum.elim_inr,Finset.mem_union,Subtype.exists]
  simp

namespace Sections
variable {L : Type} {Z : L → Type} [∀ i, MetricSpace (Z i)] {b : ∀ i, Z i}
    {P : SpectralPlacementPrices K X} {H : ∀ i, SpectralPlacementPrices K (Z i)}

omit [MetricSpace X] in
theorem tendsto_union (U : Ultrafilter L) (H : ∀ i, SpectralPlacementPrices K (Z i))
    (a c : X → Section Z b) (S T : Finset X) (hs : S.Nonempty) :
    Tendsto (fun i => (H i).diagonal
      (S.image (fun x => (a x).val i) ∪ T.image (fun x => (c x).val i))) (U : Filter L)
      (𝓝 ((prices U H b).diagonal (S.image (point U ∘ a) ∪ T.image (point U ∘ c)))) := by
  let v : ↥S ⊕ ↥T → Section Z b := Sum.elim (fun x : S => a x) (fun y : T => c y)
  have h := tendsto_price U H (Raw.diagonal (↥S ⊕ ↥T) K (Fin 2)) v
  have e₁ (i) : (fun j => (v j).val i) = Sum.elim (fun x : S => (a x).val i)
        (fun y : T => (c y).val i) := by funext j; cases j <;> rfl
  have e₂ : point U ∘ v = Sum.elim (fun x : S => (point U ∘ a) x)
        (fun y : T => (point U ∘ c) y) := by funext j; cases j <;> rfl
  simp only [e₁,e₂,diag_union _ S T hs] at h
  exact h.congr' (Eventually.of_forall fun i =>
    diag_union (H i) S T hs (fun x => (a x).val i) (fun x => (c x).val i))

variable {S : L → Finset X} {f : ∀ i, X → Z i} {o : X}

/-- A partial assignment, extended at the base point outside its finite domain. -/
def restrict (S : L → Finset X) (f : ∀ i, X → Z i) (P : SpectralPlacementPrices K X)
    (H : ∀ i, SpectralPlacementPrices K (Z i)) (hf : ∀ i, Keeps P (H i) (S i) (f i))
    (o : X) (ho : ∀ i, o ∈ S i) (hb : ∀ i, f i o = b i) (x : X) : Section Z b where
  val i := if x ∈ S i then f i x else b i
  bound := by
    refine ⟨dist o x,fun i => ?_⟩
    split
    · next h => rw [← hb i, Keeps.dist_eq (hf i) (ho i) h]
    · simp

theorem restrict_eq (hf : ∀ i, Keeps P (H i) (S i) (f i))
    (ho : ∀ i, o ∈ S i) (hb : ∀ i, f i o = b i) {i x} (hx : x ∈ S i) :
    (restrict S f P H hf o ho hb x).val i = f i x := ite_eq_left hx

theorem tendsto_private (U : Ultrafilter L) (hf : ∀ i, Keeps P (H i) (S i) (f i))
    (ho : ∀ i, o ∈ S i) (hb : ∀ i, f i o = b i)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → X)
    (hp : ∀ j, ∀ᶠ i in (U : Filter L), p j ∈ S i) :
    (prices U H b).price T ((point U ∘ restrict S f P H hf o ho hb) ∘ p) =
      P.price T p := by
  apply tendsto_nhds_unique (tendsto_price U H T (restrict S f P H hf o ho hb ∘ p))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_all.mpr hp] with i hi
  have e : (fun j => ((restrict S f P H hf o ho hb ∘ p) j).val i) = f i ∘ p :=
    funext fun j => restrict_eq hf ho hb (hi j)
  simp only [e]
  exact (hf i T p hi).symm

end Sections
end PrimeBounds
