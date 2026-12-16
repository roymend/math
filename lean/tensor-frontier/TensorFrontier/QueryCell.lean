import TensorFrontier.GameIndex

/-!
# Letter-by-letter construction of all fields of the parity word
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {D n r ℓ : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def makeCell (v : View D X Y) (q z : Coins X Y) (i j : Four) :
    Batch r ℓ → Batch r ℓ → Bounded.Entry (bound D X Y) r ℓ
  | .inl (s,a), .inl (k,b) =>
    .inl (a,b,decide (v.1 = true ∧ q = z ∧ i = j ∧ s = k))
  | .inr a,.inr b =>
    .inr (.inl (a,b,decide (v.1 = true ∧ q = z ∧ i = j)))
  | .inl (s,a),.inr b =>
    .inr (.inr (a,b,false,(s,i),fun k => compareQueries v q z k j))
  | .inr a,.inl (s,b) =>
    .inr (.inr (b,a,true,(s,j),fun k => compareQueries (reverse v) z q k i))

theorem read_pieces (G : Game D n X Y) (e f : Fin n) (q z : Coins X Y)
    (i j : Four) (a b : Batch r ℓ) :
    makeCell (G.view e f) q z i j a b =
      G.equations.table (pieceAt e q i a) (pieceAt f z j b) := by
  rcases a with ⟨s,a⟩|a <;> rcases b with ⟨k,b⟩|b
  · simp [makeCell,Game.view,Bounded.table,pieceAt,place_eq,and_assoc]
  · simp only [makeCell,Bounded.table,pieceAt,slot_condition]
  · simp only [makeCell,Bounded.table,pieceAt,slot_condition,Game.back]
  · simp [makeCell,Game.view,Bounded.table,pieceAt,place_eq]

abbrev InputLetter (D : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (r ℓ : ℕ) :=
  GameLetter D X Y (amount X Y) 4 (block r ℓ)

def translateInput : InputLetter D X Y r ℓ → Bounded.Alphabet (bound D X Y) r ℓ
  | .inl tag => .inl tag
  | .inr (i,u,v,w) =>
    .inr (i,makeCell w ((Fintype.equivFin _).symm u.1) ((Fintype.equivFin _).symm v.1)
      u.2.1 v.2.1 ((Fintype.equivFin _).symm u.2.2) ((Fintype.equivFin _).symm v.2.2))

theorem read_entry (G : Game D n X Y) (i j : Fin (n*amount X Y*4*block r ℓ)) :
    translateInput (D := D) (X := X) (Y := Y) (r := r) (ℓ := ℓ)
      (G.entry (amount X Y) 4 (block r ℓ) i j) =
    .inr (decide (i = j),G.equations.table (numbering (n * amount X Y * 4) r ℓ i)
      (numbering (n * amount X Y * 4) r ℓ j)) := by
  simp only [Game.entry,translateInput,numbered_piece,atEdge,read_pieces]

end TensorFrontier.Cubic.Parity.Projection
