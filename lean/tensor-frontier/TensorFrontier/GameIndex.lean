import TensorFrontier.EdgeQueries
import TensorFrontier.GameWord
import TensorFrontier.OccurrenceWord

/-!
# Reading a query block from an edge address
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {D n r ℓ : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

abbrev block (r ℓ : ℕ) := Fintype.card (Batch r ℓ)
abbrev Patch (X Y : Type) [Fintype X] [Fintype Y] (r ℓ : ℕ) :=
  Address (amount X Y) 4 (block r ℓ)

def place (e : Fin n) (q : Coins X Y) (i : Four) :
    Bounded.expanded (n*amount X Y) :=
  finProdFinEquiv ((unfoldIndex n X Y).symm (e,q),i)

theorem place_eq (e f : Fin n) (q z : Coins X Y) (i j : Four) :
    place e q i = place f z j ↔ e = f ∧ q = z ∧ i = j := by
  simp [place, Prod.ext_iff, and_assoc]

def pieceAt (e : Fin n) (q : Coins X Y) (i : Four) :
    Batch r ℓ → Point (Bounded.expanded (n*amount X Y)) r ℓ
  | .inl (s,v) => .inl ((place e q i,s),v)
  | .inr v => .inr (place e q i,v)

def atEdge (e : Fin n) (u : Patch X Y r ℓ) :=
  pieceAt e ((Fintype.equivFin (Coins X Y)).symm u.1) u.2.1
    ((Fintype.equivFin (Batch r ℓ)).symm u.2.2)

theorem numbered_piece (k : Fin (n * amount X Y * 4 * block r ℓ)) :
    let u := splitIndex n (amount X Y) 4 (block r ℓ) k
    numbering (n * amount X Y * 4) r ℓ k = atEdge (X := X) (Y := Y) (r := r) (ℓ := ℓ) u.1 u.2 := by
  obtain ⟨⟨e,q,i,j⟩,rfl⟩ := (splitIndex n (amount X Y) 4 (block r ℓ)).symm.surjective k
  dsimp only
  rw [apply_symm_apply]
  simp only [splitIndex,numbering,atEdge,trans_apply,symm_trans_apply,
    prodAssoc_symm_apply,prodCongr_symm,prodCongr_apply,Prod.map_apply,Equiv.refl_symm,
    Equiv.refl_apply,symm_symm,symm_apply_apply]
  generalize h : (Fintype.equivFin (Batch r ℓ)).symm j = w
  rcases w with ⟨s,v⟩|v <;>
    simp only [pieceAt,place,unfoldIndex,symm_trans_apply,prodCongr_symm,prodCongr_apply,
      Prod.map_apply,Equiv.refl_symm,Equiv.refl_apply,symm_symm,apply_symm_apply] <;> rfl

theorem slot_condition (G : Game D n X Y) (e f : Fin n) (q z : Coins X Y)
    (i j : Four) (s : Fin r) :
    G.equations.record (place e q i,s) (place f z j) =
      ((s,i),fun k => compareQueries (G.view e f) q z k j) := by
  simp only [Bounded.record,Bounded.repeatAt,place,Bounded.entry,coe_fn_symm_mk,
    symm_apply_apply,G.read_mark]

end TensorFrontier.Cubic.Parity.Projection
