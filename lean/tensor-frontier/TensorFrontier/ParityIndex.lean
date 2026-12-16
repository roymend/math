import TensorFrontier.ParityMaximum
import TensorFrontier.MatrixWords

/-!
# Numbering the cubic graph and its matrix

The only enumeration chosen by finiteness is the order inside one
fixed-size block. The growing coordinate uses the ordinary product
index on natural numbers.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

variable {X : Type} {n r : ℕ}

abbrev PortsOf (e : Fin n ≃ X) : Port (Fin n) ≃ Port X :=
  prodCongr e (Equiv.refl (Fin 3))

def number (G : Network X) (e : Fin n ≃ X) : Network (Fin n) where
  mate p := (PortsOf e).symm (G.mate (PortsOf e p))
  back := by
    intro p
    simp only [apply_symm_apply,G.back (PortsOf e p),symm_apply_apply]
  other := by
    intro p h
    exact G.other (PortsOf e p) ((e.symm_apply_eq).mp h)

theorem renumber [Fintype X] (G : Network X) (e : Fin n ≃ X) (c : X → Bool) :
    (number G e).value (c ∘ e) = G.value c := by
  unfold Network.value Network.score
  rw [← Equiv.sum_comp e (fun v => ∑ i, cut c v (G.dst v i))]
  simp [cut,Network.dst,number,PortsOf]

theorem renumber_max [Fintype X] (G : Network X) (e : Fin n ≃ X) :
    (number G e).maxCut = G.maxCut := by
  apply le_antisymm
  · let c := (number G e).best
    have h := G.cut_le (c ∘ e.symm)
    rw [← renumber G e] at h
    simp only [Function.comp_assoc,Equiv.symm_comp_self, Function.comp_id] at h
    exact h
  · rw [Network.maxCut,← renumber G e]
    exact (number G e).cut_le _

abbrev GatePoint := Inlet ⊕ Cross
abbrev Batch (r ℓ : ℕ) := (Fin r × GatePoint) ⊕ WheelPoint r ℓ

def numbering (n r ℓ : ℕ) :
    Fin (n * Fintype.card (Batch r ℓ)) ≃ Point (Fin n) r ℓ :=
  finProdFinEquiv.symm.trans <|
    (prodCongr (Equiv.refl (Fin n)) (Fintype.equivFin (Batch r ℓ)).symm).trans <|
      (prodSumDistrib (Fin n) (Fin r × GatePoint) (WheelPoint r ℓ)).trans <|
        sumCongr (prodAssoc _ _ _).symm (Equiv.refl _)

theorem vertices (n r ℓ : ℕ) : n * Fintype.card (Batch r ℓ) = order ℓ * n * r := by
  have h := Fintype.card_congr (numbering n r ℓ)
  rw [Form.card_points,Fintype.card_fin,Fintype.card_fin] at h
  exact h

end TensorFrontier.Cubic.Parity
