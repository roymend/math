import TensorFrontier.ParityCells
import TensorFrontier.PortEncoding

/-!
# The incidence word and its deterministic translation

The word has a size and threshold header, followed by a padded
matrix of incidence data. For a fixed occurrence bound, both
alphabets are finite and independent of the instance size.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

open Hardness
variable {n r ℓ : ℕ}

abbrev Letter (r ℓ : ℕ) := Tag ⊕ Bool × Cell r ℓ

def translate (W : Wheel r ℓ) : Letter r ℓ → Symbol (Fin 3)
  | .inl tag => .inl tag
  | .inr (d,c) => .inr (d,Form.decode W c)

namespace Form
variable (P : Form (Fin n) r) (W : Wheel r ℓ)

abbrev extent (n r ℓ : ℕ) := n * Fintype.card (Batch r ℓ)

def word (ℓ : ℕ) (p : Parameter) : List (Letter r ℓ) :=
  List.replicate (extent n r ℓ) (.inl none) ++
    p.1.map (fun b => .inl (some (true,b))) ++
    p.2.map (fun b => .inl (some (false,b))) ++
    (List.finRange (extent n r ℓ * extent n r ℓ)).map fun k =>
      let t : Fin (extent n r ℓ) × Fin (extent n r ℓ) := finProdFinEquiv.symm k
      .inr (decide (t.1 = t.2),P.cell (numbering n r ℓ t.1) (numbering n r ℓ t.2))

def numbered := number (P.graph W) (numbering n r ℓ)

theorem entry (k l : Fin (extent n r ℓ)) :
    decode W (P.cell (numbering n r ℓ k) (numbering n r ℓ l)) =
      matrix (P.numbered W) k l := by
  funext i j
  rw [lookup]
  simp only [matrix,numbered,number,PortsOf,Equiv.symm_apply_eq,prodCongr_apply,
    Prod.map_apply,Equiv.refl_apply]

theorem translated (p : Parameter) :
    (P.word ℓ p).map (translate W) = encode p (matrix (P.numbered W)) := by
  simp only [word,encode,header,body,List.map_append,List.map_replicate,
    List.map_map,Function.comp_def,translate,P.entry]

theorem numbered_price : (P.numbered W).maxCut = (P.graph W).maxCut :=
  renumber_max _ _

end Form

end TensorFrontier.Cubic.Parity
