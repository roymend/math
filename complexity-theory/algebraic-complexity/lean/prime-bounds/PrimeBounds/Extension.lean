import PrimeBounds.Exterior

/-! # Additive overhead on a bounded number of sites -/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open SiteTensor Filter
open scoped Classical BigOperators
namespace PrimeBounds
variable {K X A B I : Type} [Field K] [MetricSpace X]
variable {P : SpectralPlacementPrices K X}


theorem Cost.label [Fintype I] [Nonempty I] (P : SpectralPlacementPrices K X)
    (x : I → X) (o : X) : P.diagonal (Finset.univ.image x) ≤ ∑ i, dist (x i) o := by
  have h := P.transport (Raw.diagonal I K (Fin 2)) x (fun _ => o)
  rw [P.collapsed,Real.dist_eq,sub_zero] at h
  rw [← P.price_binaryDiagonal_eq]
  exact le_trans (le_abs_self _) (by simpa [Raw.diagonal] using h)

variable (P : SpectralPlacementPrices K X) [Fintype A]

theorem h₃_add (T V : Three A → K) (x y z : X) :
    h₃ P (T+V) x y z ≤ max (h₃ P T x y z) (h₃ P V x y z) + P.diagonal {x,y,z} := by
  have he : Finset.univ.image ![x,y,z] = {x,y,z} := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp
  rw [← he]
  apply Cost.add P ![x,y,z] (D := fun _ => A)
    (fun t => T (threeIx.symm t)) (fun t => V (threeIx.symm t))

theorem h₄_add (T V : Four A → K) (p q y z o : X) :
    h₄ P (T+V) p q y z ≤ max (h₄ P T p q y z) (h₄ P V p q y z) +
      (dist p o + dist q o + dist y o + dist z o) := by
  apply (Cost.add P ![p,q,y,z] (D := fun _ => A)
    (fun t => T (fourIx.symm t)) (fun t => V (fourIx.symm t))).trans
  apply add_le_add_right
  simpa [Fin.sum_univ_succ,add_assoc] using Cost.label P ![p,q,y,z] o

namespace Twist

abbrev Slots := Fin 4 ⊕ Fin 2
def extDim (A : Type) : Slots → Type := Sum.elim (fun _ => A) (fun _ => Finset A)
instance (i : Slots) : Fintype (extDim A i) := by cases i <;> simp [extDim] <;> infer_instance

def extIx : Extended A ≃ (∀ i, extDim A i) :=
  (fourIx.prodCongr twoIx).trans (Equiv.sumPiEquivProdPi (extDim A)).symm

def positions (p q y z : X) : Slots → X := Sum.elim ![p,q,y,z] ![y,z]
def extView (p q y z : X) : View X (Extended A) := View.pair (v₄ p q y z) (v₂ y z)
def h₆ (T : Extended A → K) (p q y z : X) :=
  P.price ⟨extDim A,inferInstance,fun t => T (extIx.symm t)⟩ (positions p q y z)

theorem table₆ (T : Extended A → K) (p q y z : X) :
    Table P (extView p q y z) T (h₆ P T p q y z) := by
  apply (table P (positions p q y z) extIx T).as _ (fun _ => rfl)
  intro s a b
  constructor
  · intro h
    exact ⟨⟨h (.inl 0),h (.inl 1),h (.inl 2),h (.inl 3)⟩,h (.inr 0),h (.inr 1)⟩
  · rintro ⟨⟨h1,h2,h3,h4⟩,h5,h6⟩ (i|i)
    · fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · fin_cases i
      · exact h5
      · exact h6

theorem h₆_add (T V : Extended A → K) (p q y z o : X) :
    h₆ P (T+V) p q y z ≤ max (h₆ P T p q y z) (h₆ P V p q y z) +
      (dist p o + dist q o + dist y o + dist z o + dist y o + dist z o) := by
  apply (Cost.add P (positions p q y z) (D := extDim A)
    (fun t => T (extIx.symm t)) (fun t => V (extIx.symm t))).trans
  apply add_le_add_right
  simpa [Slots,positions,Fintype.sum_sum_type,Fin.sum_univ_succ,add_assoc] using
    Cost.label P (positions p q y z) o

end Twist
end PrimeBounds
