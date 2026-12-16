import PrimeBounds.ManyWires
import PrimeBounds.Matches
import PrimeBounds.Movement
/-! # The exact price at the external ends -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}
variable {K X Y : Type} [Field K] [MetricSpace X] [MetricSpace Y]
variable {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
variable {L J H : Type} {d : ℕ} [Fintype J] [Fintype L] [Fintype H]

def quoteAt (P : SpectralPlacementPrices K X) (p : Leg J → X) (f : Row J L → K) :=
  P.price ⟨fun _ => L,inferInstance,f⟩ p

def here (p : Leg J → X) : View X (Row J L) :=
  fun x a b => ∀ i, p i = x → a i = b i

theorem quote_table (P : SpectralPlacementPrices K X) (p : Leg J → X) (f : Row J L → K) :
    Table P (here p) f (quoteAt P p f) := tablePi P (D:=fun _ => L) p f

def splitBool (L : Type) : (Bool → L) ≃ L × L where
  toFun a := (a false,a true)
  invFun r b := if b then r.2 else r.1
  left_inv a := by funext b; cases b <;> rfl
  right_inv r := rfl

def read (σ : J ≃ Fin d) : Row J L ≃ (Fin (d+1) → L × L) :=
  ((Equiv.arrowCongr (wireEnds σ).symm (Equiv.refl L)).trans
    (Equiv.curry _ _ _)).trans (Equiv.arrowCongr (Equiv.refl _) (splitBool L))

variable [Nonempty X] [Nonempty L]

theorem cost_word (P : SpectralPlacementPrices K X) (σ : J ≃ Fin d)
    (p : Leg J → X) (h : ∀ i : Fin (d+1), dist (p (leftEnd σ i)) (p (rightEnd σ i)) = 2) :
    quoteAt P p (word σ K (L:=L)) = ((d+1:ℕ):ℝ) * (2 * fee L) := by
  have ht := (many_wires (A:=L) P (fun i => p (leftEnd σ i)) (fun i => p (rightEnd σ i)) h).relabel
    (read σ)
  apply (quote_table P p _).unique
  apply ht.as
  · intro x a b
    constructor
    · intro h i hi
      obtain ⟨⟨j,e⟩,rfl⟩ := (wireEnds σ).surjective i
      cases e
      · exact (h j).1 hi
      · exact (h j).2 hi
    · intro hh t
      exact ⟨hh (leftEnd σ t),hh (rightEnd σ t)⟩
  · intro r
    rw [word_product]
    rfl

theorem target (P : SpectralPlacementPrices K X) (a : Layout k q X) :
    quoteAt P a.site (word (order k) K (L:=L)) = 2 * width k * fee L := by
  rw [cost_word P _ _ a.wires]
  unfold width
  ring

end Path
end PrimeBounds
