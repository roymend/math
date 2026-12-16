import TensorFrontier.PlacedCopy
import TensorFrontier.TaggedSum
import TensorFrontier.StateLower

/-!
# Discharging the common-label hypothesis

No extension of prices is needed. The graph application works directly
over the algebraic closure and the construction works over every infinite
field, in any characteristic.
-/
noncomputable section
open OAI OAI.Hierarchy OAI.LinearAlgebra.SpectralBooks
open SiteTensor Finset
open scoped Classical BigOperators NNReal
namespace TensorFrontier.State
open TensorFrontier.Broadcast

theorem copy_law {K X : Type} [Field K] [Infinite K] [MetricSpace X]
    (P : SpectralPlacementPrices K X) : CopyLaw P := by
  intro I inst nt x q hq T ht a b _ agree
  let U (S : Finset I) := if S = {a,b} then array T else marked T a S
  have same (S : Finset I) : ofRaw (U S) = ofRaw (marked T a S) := by
    unfold U
    split
    · next eq => subst S; exact (start T a b agree).symm
    · rfl
  refine ⟨U,by simp [U],?_,(same univ).trans (finish T a),?_⟩
  · intro bad
    exact marked_ne T a univ ht ((ofRaw_eq_zero_iff _).mp
      ((same univ).symm.trans ((ofRaw_eq_zero_iff _).mpr bad)))
  · intro S h z hz
    rw [P.price_eq_of_class_eq x (same _), P.price_eq_of_class_eq x (same S)]
    exact price_step z T a S P x hq ht (h (mem_insert_self ..)) hz

/-- Only existence of homogeneous spectral flats is used from the
upstream flat theorem. -/
theorem euclidean_of_flats {F : Type} [Field F]
    (h : AllHomogeneousFlats (AlgebraicClosure F)) : EuclideanInput F := by
  intro d hd
  obtain ⟨P⟩ := h d hd
  exact ⟨P,copy_law P.prices⟩

end TensorFrontier.State
