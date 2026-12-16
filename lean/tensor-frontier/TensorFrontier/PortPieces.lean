import TensorFrontier.RimMatching

/-!
# Joining families of pieces along their exposed contacts

The vertices of a piece are the contacts and its other vertices.
Every vertex has two rim ports. Each vertex outside the contact set
also has one matching edge. A bijection between contacts supplies the
missing edges when we join two families of pieces.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity

structure Piece (C I : Type) where
  rim : Perm (C ⊕ I)
  extra : I → I
  loopless : ∀ v, rim v ≠ v
  invol : Function.Involutive extra
  different : ∀ i, extra i ≠ i

namespace Piece
variable {C D I J X Y : Type}
variable (A : Piece C I) (B : Piece D J)
  (e : X × C ≃ Y × D)

abbrev Sites (X C I Y D J : Type) := (X × (C ⊕ I)) ⊕ (Y × (D ⊕ J))

def bridge : Sites X C I Y D J → Sites X C I Y D J
  | .inl (x,.inl c) => .inr ((e (x,c)).1, .inl (e (x,c)).2)
  | .inr (y,.inl d) => .inl ((e.symm (y,d)).1, .inl (e.symm (y,d)).2)
  | .inl (x,.inr i) => .inl (x, .inr (A.extra i))
  | .inr (y,.inr j) => .inr (y, .inr (B.extra j))

def sewn : Band (Sites X C I Y D J) where
  next := sumCongr (prodCongr (Equiv.refl X) A.rim) (prodCongr (Equiv.refl Y) B.rim)
  jump := bridge A B e
  circle := by
    rintro (⟨x,t⟩|⟨y,t⟩) <;> simp [A.loopless,B.loopless]
  twice := by
    rintro (⟨x,c|i⟩|⟨y,d|j⟩) <;>
      simp [bridge] <;> first | exact A.invol _ | exact B.invol _
  opposite := by
    rintro (⟨x,c|i⟩|⟨y,d|j⟩) <;> simp [bridge,A.different,B.different]

def score [Fintype C] [Fintype I] (u : C ⊕ I → Bool) :=
  (∑ i, bit (u i) (u (A.rim i))) +
    (∑ j, bit (u (.inr j)) (u (.inr (A.extra j)))) / 2

def paint (l : X → C ⊕ I → Bool) (r : Y → D ⊕ J → Bool) :
    Sites X C I Y D J → Bool
  | .inl (x,i) => l x i
  | .inr (y,j) => r y j

end Piece

end TensorFrontier.Cubic.Parity
