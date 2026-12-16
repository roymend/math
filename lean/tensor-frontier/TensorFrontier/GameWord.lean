import TensorFrontier.PairViews

/-!
# A word for a projection game

The table has one row block and one column block per edge. Each
entry stores the local coordinates and the view of the two edges.
The three dimensions of the block address are fixed positive
integers, independent of the number of edges.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness

abbrev Address (a b c : ℕ) := Fin a × Fin b × Fin c

abbrev GameLetter (D : ℕ) (X Y : Type) (a b c : ℕ) :=
  Tag ⊕ Bool × Address a b c × Address a b c × View D X Y

def splitIndex (n a b c : ℕ) :
    Fin (n*a*b*c) ≃ Fin n × Address a b c :=
  finProdFinEquiv.symm.trans <|
    (prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans <|
    (prodAssoc _ _ _).trans <|
    (prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans <|
    prodAssoc _ _ _

namespace Game
variable {D n : ℕ} {X Y : Type} (G : Game D n X Y)

def entry (a b c : ℕ) (i j : Fin (n*a*b*c)) : GameLetter D X Y a b c :=
  let u := splitIndex n a b c i
  let v := splitIndex n a b c j
  .inr (decide (i = j),u.2,v.2,G.view u.1 v.1)

def word (a b c : ℕ) (p : Parameter) : List (GameLetter D X Y a b c) :=
  List.replicate (n*a*b*c) (.inl none) ++
    p.1.map (fun x => .inl (some (true,x))) ++
    p.2.map (fun x => .inl (some (false,x))) ++
    (List.finRange (n*a*b*c * (n*a*b*c))).map fun k =>
      G.entry a b c (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

end Game

end TensorFrontier.Cubic.Parity.Projection
